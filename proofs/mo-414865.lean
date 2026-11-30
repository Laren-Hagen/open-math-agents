import OMAStatements.S_mo_414865
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic

open Polynomial
noncomputable section
namespace NodalCurve

private abbrev R := ℚ[X]
private def node : Subring R := (evalRingHom (1 : ℚ)).eqLocus (evalRingHom 2)
private abbrev B := ↥node
private abbrev A := Localization.Away (X : R)
private abbrev loc := algebraMap R A
private abbrev incl : B →+* A := loc.comp node.subtype
private def p : Ideal B := RingHom.ker ((evalRingHom (0 : ℚ)).comp node.subtype)
private theorem inj : Function.Injective loc :=
  IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero : (X:R) ≠ 0))

private theorem integral : Algebra.IsIntegral B R := by
  constructor
  intro f
  let b : B := ⟨C (f.eval 1 + f.eval 2), by change eval 1 _ = eval 2 _; simp⟩
  let c : B := ⟨f^2 - b.val*f, by
    change eval 1 _ = eval 2 _
    simp [b]
    ring⟩
  refine ⟨X ^ 2 - (C b * X + C c), monic_X_pow_sub (lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)), ?_⟩
  · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)
  · exact lt_of_le_of_lt degree_C_le (by decide)
  · change aeval f (X ^ 2 - (C b * X + C c)) = 0
    simp only [map_sub, map_pow, aeval_X, map_add, map_mul, aeval_C]
    change f ^ 2 - (b.val*f + (f^2-b.val*f)) = 0
    ring

private theorem dimB : Ring.DimensionLEOne B := by
  let _ := integral
  constructor
  intro P hP hprime
  obtain ⟨Q,hQ,hcom⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := R) P
    (by rw [(RingHom.injective_iff_ker_eq_bot (algebraMap B R)).mp (show Function.Injective (algebraMap B R) from Subtype.val_injective)]; exact bot_le)
  have hne : Q ≠ ⊥ := by
    rintro rfl
    apply hP
    rw [← hcom]
    exact (RingHom.injective_iff_ker_eq_bot (algebraMap B R)).mp Subtype.val_injective
  have := hQ.isMaximal hne
  rw [← hcom]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q

/-- A polynomial that becomes a unit after inverting X is a unit times a power of X.
Equal values at 1 and 2 prevent a positive power from vanishing at 0. -/
private theorem nonunit (f : B) (hf : f ∈ p) : ¬ IsUnit (incl f) := by
  intro hu
  obtain ⟨n,hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := A) (y := f.val) (X:R)).mp hu
  obtain ⟨k,_,hassoc⟩ := (dvd_prime_pow (prime_X (R := ℚ)) n).mp hn
  obtain ⟨v,hv⟩ := hassoc
  obtain ⟨c,hc,hcv⟩ := Polynomial.isUnit_iff.mp v.isUnit
  have shape : f.val * C c = X ^ k := by simpa [hcv] using hv
  have h₀ : eval 0 f.val = 0 := hf
  have h₁ : eval 1 f.val = eval 2 f.val := f.property
  have e1 := congrArg (eval (1 : ℚ)) shape
  have e2 := congrArg (eval (2 : ℚ)) shape
  simp at e1 e2
  have hk : k = 0 := by
    by_contra! hk
    have hp : (1 : ℚ) < 2 ^ k := one_lt_pow₀ (by norm_num) hk
    rw [h₁] at e1
    linarith
  have e0 := congrArg (eval (0 : ℚ)) shape
  simp [hk,h₀] at e0

private def s : R := (C (1/2 : ℚ)) * ((C 3)*X-X^2)
private def b : B := ⟨s, by change eval 1 _ = eval 2 _; norm_num [s]⟩
private def c : B := ⟨X*(1-s), by change eval 1 _ = eval 2 _; norm_num [s]⟩
private theorem bp : b ∈ p := by change eval 0 s = 0; simp [s]
private theorem cp : c ∈ p := by change eval 0 (X*(1-s)) = 0; simp
private theorem bn : b ≠ 0 := by
  intro h
  have e := congrArg (fun g : B => eval 1 g.val) h
  norm_num [b,s] at e

private theorem dim_one (K : Type) [CommRing K] [IsDomain K] [Ring.DimensionLEOne K]
    (a : K) (ha : a ≠ 0) (hu : ¬ IsUnit a) : ringKrullDim K = 1 := by
  refine eq_of_le_of_not_lt ?_ ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · intro h
    have hh : ringKrullDim K ≤ 0 := Order.le_of_lt_succ h
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at hh
    obtain ⟨v,hv⟩ := (Ring.KrullDimLE.isField_of_isDomain (R := K)).mul_inv_cancel ha
    exact hu (isUnit_iff_exists_inv.mpr ⟨v,hv⟩)

end NodalCurve
open NodalCurve in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414865.main) := by
  intro h
  let _ : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero : (X:R) ≠ 0))
  let _ : IsDedekindDomain A := IsLocalization.isDedekindDomain R
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero : (X:R) ≠ 0)) A
  let _ := dimB
  have hi : Function.Injective incl := inj.comp Subtype.val_injective
  have hA := dim_one A (incl b) (fun hz => bn (hi (hz.trans (map_zero incl).symm))) (nonunit b bp)
  have hB := dim_one B b bn (fun hh => nonunit b bp (hh.map incl))
  obtain ⟨P,hP,heq⟩ := (h B A incl hi hB hA p (RingHom.ker_isPrime _) ).mpr nonunit
  have hb : incl b ∈ P := (heq ▸ bp : b ∈ P.comap incl)
  have hc : incl c ∈ P := (heq ▸ cp : c ∈ P.comap incl)
  have hx : loc X ∈ P := by
    have eqn : incl c + loc X * incl b = loc X := by
      change loc (X*(1-s)) + loc X * loc s = loc X
      rw [← map_mul, ← map_add]
      congr 1
      ring
    exact eqn ▸ P.add_mem hc (P.mul_mem_left _ hb)
  exact hP.ne_top (P.eq_top_of_isUnit_mem hx (IsLocalization.Away.algebraMap_isUnit (S := A) X))
