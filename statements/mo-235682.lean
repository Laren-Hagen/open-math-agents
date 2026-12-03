import Mathlib

/-!
# Mahler's theorem in the primes

Stanley Yao Xiao asks for an asymptotic count of ordered pairs of signed primes
in the expanding region cut out by an irreducible binary form.
Source: https://mathoverflow.net/questions/235682
-/

namespace OMA.S_mo_235682

open Filter MeasureTheory
open scoped Topology BigOperators

abbrev BinaryForm := MvPolynomial (Fin 2) ℤ

/-- The Euclidean area of the unit sublevel set of the absolute value of the form. -/
noncomputable def area (F : BinaryForm) : ℝ :=
  (volume {z : ℝ × ℝ | |MvPolynomial.eval₂ (Int.castRingHom ℝ) ![z.1, z.2] F| ≤ 1}).toReal

/-- Both coordinates are signed primes. The order of the coordinates matters. -/
noncomputable def primePairCount (F : BinaryForm) (Z : ℝ) : ℕ :=
  Set.ncard {z : ℤ × ℤ | z.1.natAbs.Prime ∧ z.2.natAbs.Prime ∧
    (|MvPolynomial.eval ![z.1, z.2] F| : ℤ) ≤ Z}

/-- Partial products over the primes in their usual increasing order. -/
noncomputable def partialProduct (μ : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, μ p

/-- The local factors may depend on the form. The question gives no formula
for them. Their product is the positive constant multiplying the geometric term. -/
theorem main :
    ∀ (F : BinaryForm) (d : ℕ), 3 ≤ d → F.IsHomogeneous d →
      Irreducible (MvPolynomial.map (Int.castRingHom ℚ) F) →
      ∃ (μ : ℕ → ℝ) (P : ℝ), 0 < P ∧
        Tendsto (partialProduct μ) atTop (𝓝 P) ∧
        Tendsto (fun Z : ℝ => (primePairCount F Z : ℝ) /
          (area F * P * (d : ℝ) ^ 2 * Z ^ (2 / (d : ℝ)) / (Real.log Z) ^ 2))
          atTop (𝓝 1) := by
  sorry

end OMA.S_mo_235682
