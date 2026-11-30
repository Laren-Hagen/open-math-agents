import OMAStatements.S_mo_191964
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

open Set Matrix

namespace LaplacianBound

private abbrev rowForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) :=
  diagonal (fun i => ∑ j, A i j) - A + diagonal e

/-- If every shift on the unit interval were invertible, the minimum coordinate
of the solution to the shifted system with right hand side one would cross zero. -/
private theorem singular_shift {n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (e : Fin n → ℝ) (he : ∀ i, e i ∈ Icc 0 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, (rowForm A e - t • 1).det = 0 := by
  classical
  by_contra! h
  let S := fun t : ℝ => rowForm A e - t • 1
  let b := fun _ : Fin n => (1 : ℝ)
  let x := fun t : ℝ => (S t).det⁻¹ • (S t).cramer b
  let m := fun t : ℝ => Finset.univ.inf' Finset.univ_nonempty (x t)
  have hS : Continuous S := continuous_const.sub (continuous_id.smul continuous_const)
  have hx (i : Fin n) : ContinuousOn (fun t => x t i) (Icc 0 1) := by
    exact (hS.matrix_det.continuousOn.inv₀ (fun t ht => h t ht)).mul
      (((continuous_apply i).comp (hS.matrix_cramer (continuous_const (y := b)))).continuousOn)
  have hm : ContinuousOn m (Icc 0 1) :=
    ContinuousOn.finset_inf'_apply Finset.univ_nonempty (fun i _ => hx i)
  have key (t : ℝ) (ht : t ∈ Icc 0 1) : ∃ i, 1 ≤ (e i - t) * m t := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty (x t)
    have hmin : ∀ j, m t ≤ x t j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
    have eqn : S t *ᵥ x t = b := by
      dsimp only [x]
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ (h t ht), one_smul]
    have row := congrFun eqn i
    change ((rowForm A e - t • 1) *ᵥ x t) i = 1 at row
    simp only [rowForm, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal] at row
    have hs : (∑ j, A i j) * m t ≤ (A *ᵥ x t) i := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmin j) (ha i j)
    have hi' : m t = x t i := hi
    rw [← hi'] at row
    exact ⟨i, by linarith⟩
  obtain ⟨i, hi⟩ := key 0 (by simp)
  obtain ⟨j, hj⟩ := key 1 (by simp)
  have pos : 0 < m 0 := by
    by_contra! hn
    exact (by linarith : ¬ (1 : ℝ) ≤ 0) (hi.trans (mul_nonpos_of_nonneg_of_nonpos (by simpa using (he i).1) hn))
  have neg : m 1 < 0 := by
    by_contra! hn
    exact (by linarith : ¬ (1 : ℝ) ≤ 0) (hj.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he j).2) hn))
  obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hm ⟨neg.le,pos.le⟩
  obtain ⟨k,hk⟩ := key t ht
  rw [hzero,mul_zero] at hk
  linarith

end LaplacianBound

theorem OMA.solution : type_of% @OMA.S_mo_191964.main := by
  classical
  intro n A hA e he hne M hM _
  have : Nonempty (Fin n) := by
    by_contra! h
    exact hne (funext fun i => isEmptyElim i)
  have ha i j : 0 ≤ A i j := by rcases hA i j with h | h <;> simp [h]
  have hb i : e i ∈ Icc (0 : ℝ) 1 := by rcases he i with h | h <;> simp [h]
  have sing : ∃ t ∈ Icc (0 : ℝ) 1, (M - t • 1).det = 0 := by
    rcases hM with rfl | rfl
    · exact LaplacianBound.singular_shift A ha e hb
    · obtain ⟨t,ht,hdet⟩ := LaplacianBound.singular_shift A.transpose (fun i j => ha j i) e hb
      refine ⟨t,ht,?_⟩
      rw [← Matrix.det_transpose]
      simpa [LaplacianBound.rowForm, Matrix.transpose_sub, Matrix.transpose_add] using hdet
  obtain ⟨t,ht,hdet⟩ := sing
  obtain ⟨v,hv,heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨t,ht.1,ht.2,v,hv,?_⟩
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] using heq
