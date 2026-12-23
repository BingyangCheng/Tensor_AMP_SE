import AmpLean.SourcePathChronological
import AmpLean.NativeSourceQueryReadout

/-! Concrete static rows and native arrays decoded from the actual source
corrected path. The new and saved scalar queries are the corresponding
channels of these decoded arrays on the same tensor sample. -/

namespace AmpLean
set_option maxHeartbeats 2800000

section Path
variable {p : ℕ} {I P : Fin p → Type}
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ)
    (Θ : ℕ → (n : Fin p) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : Fin p) → NativeCovariance (P n))
    (f : (n : Fin p) → ℕ → EuclideanSpace ℝ (P n) →
      NativeCovariance (P n) → EuclideanSpace ℝ (P n)) (H : ℕ)

noncomputable def nativeSourceStaticRows (n : Fin p)
    (z : NativeArrays I P × NativeArrays I P) (i : (m : Fin p) × I m) :
    (P n ⊕ P n) → ℝ :=
  if h : i.1 = n then Sum.elim (z.1 n (h ▸ i.2)) (z.2 n (h ▸ i.2)) else 0

omit [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]
  [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)] in
theorem nativeSourceStaticRows_mode (A X₀ : NativeArrays I P) (n : Fin p) (i : I n) :
    nativeSourceStaticRows n (A,X₀) ⟨n,i⟩ = Sum.elim (A n i) (X₀ n i) := by
  simp [nativeSourceStaticRows]

noncomputable def nativeSourcePathRow
    (β : (u : ℕ) → GaussianStackIndex Unit u → Fin p → ℝ)
    (γ G : (Fin p → ((m : Fin p) × I m)) → ℝ)
    (A X₀ : NativeArrays I P) (n : Fin p) (i : I n) :
    EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit (H*L)) :=
  sourcePathRow nativeSourceStaticRows Sigma.fst
    (nativeSourceQueries ord hL C Θ K f H) β γ G (A,X₀) (H*L) n ⟨n,i⟩

noncomputable def nativeSourcePathResidual
    (β : (u : ℕ) → GaussianStackIndex Unit u → Fin p → ℝ)
    (γ G : (Fin p → ((m : Fin p) × I m)) → ℝ)
    (A X₀ : NativeArrays I P) (n : Fin p) (i : I n) :
    EuclideanSpace ℝ (NativePopulationIndex (P n) H) :=
  nativeSourceResidualReadout ord C n H (nativeSourcePathRow ord hL C Θ K f H β γ G A X₀ n i)

noncomputable def nativeSourceDecodedIterate
    (β : (u : ℕ) → GaussianStackIndex Unit u → Fin p → ℝ)
    (γ G : (Fin p → ((m : Fin p) × I m)) → ℝ)
    (A X₀ : NativeArrays I P) (t : Fin (H+1)) : NativeArrays I P :=
  fun n i => nativePopulationIterate (f n) (fun u => Θ u n) (fun u => K u n) H t
    (nativeSourcePathResidual ord hL C Θ K f H β γ G A X₀ n i)

noncomputable def nativeSourceDecodedField
    (β : (u : ℕ) → GaussianStackIndex Unit u → Fin p → ℝ)
    (γ G : (Fin p → ((m : Fin p) × I m)) → ℝ)
    (A X₀ : NativeArrays I P) (t : Fin H) : NativeArrays I P :=
  fun n i => nativePopulationField (fun u => Θ u n) H t
    (nativeSourcePathResidual ord hL C Θ K f H β γ G A X₀ n i)

variable (β : (u : ℕ) → GaussianStackIndex Unit u → Fin p → ℝ)
    (γ G : (Fin p → ((m : Fin p) × I m)) → ℝ)
    (A X₀ : NativeArrays I P)

theorem nativeSourceDecodedIterate_initial :
    nativeSourceDecodedIterate ord hL C Θ K f H β γ G A X₀ ⟨0,by omega⟩ = X₀ := by
  funext n i a
  rw [nativeSourceDecodedIterate,nativePopulationIterate_zero]
  change nativeSourcePathRow ord hL C Θ K f H β γ G A X₀ n i (Sum.inl (Sum.inr a)) = _
  rw [nativeSourcePathRow,sourcePathRow_static,nativeSourceStaticRows_mode]
  rfl

theorem nativeSourceDecodedIterate_successor (t : Fin H) :
    nativeSourceDecodedIterate ord hL C Θ K f H β γ G A X₀ ⟨t.val+1,by omega⟩ =
      fun n => nativeDenoiseArray (f n t) (nativeSourceDecodedField ord hL C Θ K f H β γ G A X₀ t n)
        (K t n) := by
  funext n i a
  rw [nativeSourceDecodedIterate,nativePopulationIterate_succ]
  rfl

theorem nativeSourcePath_newQuery (u : ℕ) (hu : u < H*L) :
    sourceRowQueries nativeSourceStaticRows Sigma.fst
        (nativeSourceQueries ord hL C Θ K f H) u
        (sourceCorrectedPath
          (sourceRowQueries nativeSourceStaticRows Sigma.fst (nativeSourceQueries ord hL C Θ K f H))
          Sigma.fst β γ G (A,X₀) u) =
      nativeChannelQuery
        (nativeSourceDecodedIterate ord hL C Θ K f H β γ G A X₀
          ⟨u/L,(nativeMacro_lt_horizon hL H u hu).trans (Nat.lt_succ_self H)⟩)
        (nativeMicroChannel ord hL u) := by
  funext i
  rcases i with ⟨n,i⟩
  rw [sourcePathRow_newQuery_prefix _ _ _ _ _ _ _ (H*L) u hu.le]
  rw [nativeSourceQueries_full_readout ord hL C Θ K f H u hu.le n none hu]
  rfl

theorem nativeSourcePath_savedQuery (u : ℕ) (hu : u ≤ H*L)
    (r : GaussianStackIndex Unit u) :
    (fun i => sourceHistoryQueries
      (sourceRowQueries nativeSourceStaticRows Sigma.fst (nativeSourceQueries ord hL C Θ K f H)) u
      (sourceCorrectedPath
        (sourceRowQueries nativeSourceStaticRows Sigma.fst (nativeSourceQueries ord hL C Θ K f H))
        Sigma.fst β γ G (A,X₀) u) i r) =
      nativeChannelQuery
        (nativeSourceDecodedIterate ord hL C Θ K f H β γ G A X₀
          ⟨sourceStackClock u r/L,
            (nativeMacro_lt_horizon hL H _ ((sourceStackClock_lt u r).trans_le hu)).trans
              (Nat.lt_succ_self H)⟩)
        (nativeMicroChannel ord hL (sourceStackClock u r)) := by
  funext i
  rcases i with ⟨n,i⟩
  rw [source_history_queries_row_representation _ _ _
    (nativeSourceQueries_prefix ord hL C Θ K f H)]
  change nativeSourceQueries ord hL C Θ K f H u n (some r)
    (sourcePathRow nativeSourceStaticRows Sigma.fst
      (nativeSourceQueries ord hL C Θ K f H) β γ G (A,X₀) u n ⟨n,i⟩) = _
  rw [← sourcePathRow_chronologicalPrefix _ _ _ _ _ _ _ (H*L) u hu]
  rw [nativeSourceQueries_full_readout ord hL C Θ K f H u hu n (some r)
    ((sourceStackClock_lt u r).trans_le hu)]
  rfl

end Path
end AmpLean
