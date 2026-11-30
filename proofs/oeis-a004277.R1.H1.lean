import OMAReductions.R_oeis_a004277_R1
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-!
OEIS A004277, https://oeis.org/A004277. A sieve finds a candidate pair
for each gap. The certificates independently check both endpoint
primalities and every interior composite by trial division. The
bridge to the indexed gap uses Mathlib's Nat.nth_count_eq_sInf.
-/

namespace OMA.A004277

/-- The next prime after `p` is the least prime at least `p + 1`. -/
lemma gap_of_consecutive_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p < q) (hnone : ∀ t : ℕ, p < t → t < q → ¬ Nat.Prime t) :
    ∃ n : ℕ, Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n = q - p := by
  have hleast : IsLeast {t : ℕ | Nat.Prime t ∧ p + 1 ≤ t} q := by
    refine ⟨⟨hq, Nat.succ_le_of_lt hpq⟩, ?_⟩
    intro t ht
    exact le_of_not_gt fun hlt => hnone t (Nat.lt_of_succ_le ht.2) hlt ht.1
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  rw [Nat.nth_count hp, ← Nat.count_succ_eq_succ_count hp, Nat.nth_count_eq_sInf,
    hleast.csInf_eq]

/-- Starting prime for each positive even gap through 100, indexed by half the gap minus one. -/
def gapStart (i : Fin 50) : ℕ :=
  (#[3, 7, 23, 89, 139, 199, 113, 1831, 523, 887,
     1129, 1669, 2477, 2971, 4297, 5591, 1327, 9551, 30593, 19333,
     16141, 15683, 81463, 28229, 31907, 19609, 35617, 82073, 44293, 43331,
     34061, 89689, 162143, 134513, 173359, 31397, 404597, 212701, 188029, 542603,
     265621, 461717, 155921, 544279, 404851, 927869, 1100977, 360653, 604073, 396733] : Array ℕ)[i.val]!

def gapLength (i : Fin 50) : ℕ := 2 * (i.val + 1)

/-- Check possible divisors up to the square root, including the endpoint. -/
def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ ¬ d ∣ n))

lemma primeTest_spec (n : ℕ) : primeTest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun d hd hs => (h d (by omega)).resolve_left (by omega)⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun d hd => or_iff_not_imp_left.mpr fun h2 => h d (by omega) (by omega)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma table_valid (i : Fin 50) :
    (gapStart i).Prime ∧ (gapStart i + gapLength i).Prime ∧
      ∀ j : Fin (gapLength i), 0 < j.val → ¬ (gapStart i + j.val).Prime := by
  simp only [← primeTest_spec]
  fin_cases i <;> decide +kernel

end OMA.A004277

open OMA.A004277 in
theorem OMA.solution : OMA.R_oeis_a004277_R1.H1 := by
  intro k hpos heven hle
  obtain ⟨j, hj⟩ := heven
  let i : Fin 50 := ⟨j - 1, by omega⟩
  have hi : gapLength i = k := by
    simp only [gapLength, i]
    omega
  obtain ⟨hp, hq, hnone⟩ := table_valid i
  have hlt : gapStart i < gapStart i + gapLength i :=
    Nat.lt_add_of_pos_right (by simp [gapLength])
  obtain ⟨n, hn⟩ := gap_of_consecutive_primes hp hq hlt fun r hs he => by
    let j : Fin (gapLength i) := ⟨r - gapStart i, by omega⟩
    have hj : gapStart i + j.val = r := by dsimp [j]; omega
    exact hj ▸ hnone j (by dsimp [j]; omega)
  refine ⟨n, ?_⟩
  change Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n = k
  rw [hn, Nat.add_sub_cancel_left, hi]
