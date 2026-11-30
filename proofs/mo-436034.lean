import OMAStatements.S_mo_436034
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Order.Filter
import Mathlib.Tactic

open Set Filter Topology

namespace HarmonicBlocks

private def hits (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :=
  (Finset.Icc 1 n).filter P

/-- A positive density of one quarter gives a hit in every sufficiently late block. -/
private theorem block_hit (P : ℕ → Prop) [DecidablePred P]
    (h : Tendsto (fun n : ℕ => ((hits P n).card : ℝ) / n) atTop (𝓝 (1/4 : ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∃ k, 10*n < k ∧ k ≤ 11*n ∧ P k := by
  have hl := h.eventually_const_lt (show (49/200 : ℝ) < 1/4 by norm_num)
  have hu := h.eventually_lt_const (show (1/4 : ℝ) < 51/200 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.and hu)
  apply eventually_atTop.2
  refine ⟨N+1, fun n hn => ?_⟩
  have h1 := (hN (11*n) (by omega)).1
  have h2 := (hN (10*n) (by omega)).2
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h1 h2
  have h1' := (lt_div_iff₀ (show 0 < 11*(n:ℝ) by positivity)).mp h1
  have h2' := (div_lt_iff₀ (show 0 < 10*(n:ℝ) by positivity)).mp h2
  by_contra! hnone
  have sub : hits P (11*n) ⊆ hits P (10*n) := by
    intro k hk
    obtain ⟨hk,hp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, le_of_not_gt fun hgt => hnone k hgt hhi hp⟩, hp⟩
  have hc : ((hits P (11*n)).card : ℝ) ≤ (hits P (10*n)).card := by exact_mod_cast Finset.card_le_card sub
  linarith

private theorem increment (N : ℕ) (hN : 0 < N) (k : ℕ) :
    0 ≤ (harmonic (N+k) : ℝ) - harmonic N ∧
    (harmonic (N+k) : ℝ) - harmonic N ≤ (k : ℝ) / N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, harmonic_succ]
    simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_succ]
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hpos : (0 : ℝ) ≤ ((N : ℝ) + k + 1)⁻¹ := by positivity
    have hinv : ((N : ℝ) + k + 1)⁻¹ ≤ 1 / N := by
      rw [← one_div]
      exact one_div_le_one_div_of_le hn (by linarith [Nat.cast_nonneg (α := ℝ) k] : (N:ℝ) ≤ N + k + 1)
    rw [add_div]
    constructor <;> linarith [ih.1,ih.2]

end HarmonicBlocks
open HarmonicBlocks in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436034.main) := by
  intro equi
  let f := fun k : ℕ => Int.fract (harmonic k : ℝ)
  have h₁ := block_hit (fun k => 0 ≤ f k ∧ f k < 1/4)
    (by simpa [hits,f] using equi 0 (1/4) (by norm_num) (by norm_num) (by norm_num))
  have h₂ := block_hit (fun k => 1/2 ≤ f k ∧ f k < 3/4)
    (by convert equi (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num) using 2 <;> norm_num [hits,f])
  obtain ⟨n,⟨p,hp,p',fp⟩,⟨q,hq,q',fq⟩,hn⟩ :=
    (h₁.and (h₂.and (eventually_gt_atTop 0))).exists
  have bound (k : ℕ) (lo : 10*n < k) (hi : k ≤ 11*n) :
      0 ≤ (harmonic k : ℝ) - harmonic (10*n) ∧
      (harmonic k : ℝ) - harmonic (10*n) ≤ 1/10 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le lo.le
    obtain ⟨hlo,hhi⟩ := increment (10*n) (by omega) l
    refine ⟨hlo, hhi.trans ?_⟩
    have hl : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by omega)
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < 10*n by omega))]
    push_cast
    linarith
  obtain ⟨p₁,p₂⟩ := bound p hp p'
  obtain ⟨q₁,q₂⟩ := bound q hq q'
  change 0 ≤ (harmonic p : ℝ) - ⌊(harmonic p : ℝ)⌋ ∧ (harmonic p : ℝ) - ⌊(harmonic p : ℝ)⌋ < 1/4 at fp
  change 1/2 ≤ (harmonic q : ℝ) - ⌊(harmonic q : ℝ)⌋ ∧ (harmonic q : ℝ) - ⌊(harmonic q : ℝ)⌋ < 3/4 at fq
  let z := ⌊(harmonic p : ℝ)⌋ - ⌊(harmonic q : ℝ)⌋
  have hz : (0 : ℝ) < (z : ℝ) ∧ (z : ℝ) < 1 := by
    unfold z
    push_cast
    constructor <;> linarith [fp.1,fp.2,fq.1,fq.2]
  have hlow : (0 : ℤ) < z := by exact_mod_cast hz.1
  have hhigh : z < (1 : ℤ) := by exact_mod_cast hz.2
  omega
