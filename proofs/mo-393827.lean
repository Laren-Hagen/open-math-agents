import OMAStatements.S_mo_393827
import Mathlib

/-! Choose a smooth compactly supported bump for each node in the complement
of all the other nodes. Their weighted sum interpolates the prescribed data. -/

theorem OMA.solution : type_of% @OMA.S_mo_393827.main := by
  classical
  intro k _ n m I _ e y he
  let others (i : Fin I) := e '' ({i}ᶜ : Set (Fin I))
  have near (i : Fin I) : (others i)ᶜ ∈ nhds (e i) := by
    apply (Set.toFinite _ |>.image e).isClosed.isOpen_compl.mem_nhds
    rintro ⟨j, hj, eq⟩
    exact hj (he eq)
  choose b support compact smooth _ value using
    fun i => exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (near i)
  let f := ∑ i, fun x => b i x • y i
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    have eq : f = fun x => ∑ i, b i x • y i := by funext x; simp [f, Finset.sum_apply]
    rw [eq]
    exact ContDiff.sum (fun i _ => (smooth i).smul contDiff_const)
  have hc : HasCompactSupport f :=
    Finset.sum_induction _ _ (fun _ _ => HasCompactSupport.add) HasCompactSupport.zero
      (fun i _ => (compact i).smul_right (f' := fun _ => y i))
  refine ⟨f, hf.of_le (by exact_mod_cast le_top), ?_, ?_⟩
  · apply ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1) (hc.iteratedFDeriv k)
    · exact hf.iteratedFDeriv_right (by exact_mod_cast le_top)
    · simp
  · intro i
    simp only [f, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · rw [value i, one_smul]
    · intro j _ hji
      have outside : e i ∉ tsupport (b j) := fun h => support j h ⟨i, Ne.symm hji, rfl⟩
      rw [image_eq_zero_of_notMem_tsupport outside, zero_smul]
    · simp
