import OMAStatements.S_mo_172483

open Filter Topology
open OMA.S_mo_172483
namespace TwoBases

/-- A periodic tail with balanced blocks has the prescribed digit frequency. -/
private theorem frequency (P : ℕ → Prop) [DecidablePred P] (m k b : ℕ)
    (hk : 0 < k) (hb : 0 < b)
    (hp : ∀ n, m ≤ n → (P (n+k) ↔ P n))
    (hc : b * Nat.count (fun j => P (m+j)) k = k) :
    Tendsto (fun n : ℕ => ((Finset.range n).filter P).card / (n : ℝ)) atTop (𝓝 (1/(b:ℝ))) := by
  let c := Nat.count (fun j => P (m+j)) k
  have block (n : ℕ) (hn : m ≤ n) : Nat.count P (n+k) = Nat.count P n + c := by
    induction n, hn using Nat.le_induction with
    | base => exact Nat.count_add P m k
    | succ n hn ih =>
      rw [show n+1+k=n+k+1 by omega,Nat.count_succ,Nat.count_succ P n,ih]
      simp only [hp n hn]
      omega
  have discrepancy (n : ℕ) :
      |(b:ℝ) * (Nat.count P n : ℝ) - n| ≤ (b+1 : ℝ) * (m+k) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < m+k
      · have hl : (Nat.count P n : ℝ) ≤ n := by exact_mod_cast (Nat.count_le P (n := n))
        have h' : (n:ℝ) ≤ (m:ℝ)+k := by exact_mod_cast hn.le
        rw [abs_le]
        constructor <;> nlinarith [mul_le_mul_of_nonneg_left (hl.trans h') (show 0 ≤ (b:ℝ) by positivity),
          (Nat.cast_nonneg (Nat.count P n) : (0:ℝ) ≤ _),mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ _) (Nat.cast_nonneg (Nat.count P n))]
      · have he : n-k+k = n := by omega
        have h := block (n-k) (by omega)
        rw [he] at h
        have h' := ih (n-k) (by omega)
        have hk' : (b:ℝ) * c = k := by exact_mod_cast hc
        have he' : ((n-k : ℕ) : ℝ) + k = n := by exact_mod_cast he
        rw [h,Nat.cast_add]
        convert h' using 2
        linarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (((b+1:ℝ)*(m+k))/(ε*b))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have large := (div_lt_iff₀ (mul_pos hε hb')).mp (hN.trans_le hNn)
  rw [Real.dist_eq,← Nat.count_eq_card_filter_range]
  have eqn : (Nat.count P n : ℝ) / n - 1/b = ((b:ℝ) * Nat.count P n - n) / (n*b) := by field_simp
  rw [eqn,abs_div,abs_of_pos (mul_pos hn' hb'),div_lt_iff₀ (mul_pos hn' hb')]
  exact (discrepancy n).trans_lt (by linarith [large])

private def q (k : ℕ) := 19 * 3 ^ k
private def periodHalf (k : ℕ) := 9 * 3 ^ k

private theorem divides (k : ℕ) : q k ∣ 2 ^ periodHalf k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    let A := 2 ^ periodHalf k
    have h3 : A % 3 = 2 := by
      change 2 ^ (9 * 3 ^ k) % 3 = 2
      have ho : Odd (9 * 3 ^ k) := (by decide : Odd 9).mul ((by decide : Odd 3).pow)
      obtain ⟨j,hj⟩ := ho
      rw [hj,pow_add,pow_mul]
      simp [Nat.mul_mod,Nat.pow_mod]
    have Apos : 1 ≤ A := Nat.one_le_two_pow
    have hle : A ≤ A*A+1 := by nlinarith [Nat.mul_le_mul_right A Apos]
    have hp : 3 ∣ (A*A + 1 - A) := by
      let j := A / 3
      have hj : A = 3*j+2 := by dsimp [j]; omega
      refine ⟨3*j*j+3*j+1,?_⟩
      rw [Nat.sub_eq_iff_eq_add hle,hj]
      ring
    show q (k+1) ∣ 2 ^ periodHalf (k+1) + 1
    rw [show q (k+1)=q k*3 by simp [q,pow_succ,mul_assoc],
      show periodHalf (k+1)=periodHalf k*3 by simp [periodHalf,pow_succ,mul_assoc],pow_mul]
    have he : A*A+1-A+A = A*A+1 := Nat.sub_add_cancel hle
    convert Nat.mul_dvd_mul ih hp using 1
    change A ^ 3 + 1 = (A+1)*(A*A+1-A)
    nlinarith [congrArg (fun t => t*(A+1)) he]

private theorem digit_inv (b Q n : ℕ) : digit (1/(Q:ℚ)) b n = (b^(n+1)/Q)%b := by
  rw [digit,mul_one_div,← Nat.cast_pow,Nat.floor_div_natCast,Nat.floor_natCast]

/-- The shifted powers sum to an even multiple of the denominator. The two nonzero
remainders give one carry, so the two quotient digits have opposite parity. -/
private theorem binary_pair (k n : ℕ) :
    digit (1/(q k : ℚ)) 2 n + digit (1/(q k : ℚ)) 2 (n+periodHalf k) = 1 := by
  let Q := q k
  let a := 2^(n+1)
  let b := 2^(n+periodHalf k+1)
  have hQ : 0 < Q := by dsimp [Q,q]; positivity
  have hnot : ¬ Q ∣ a := by
    intro hd
    have h19 : 19 ∣ a := (show 19 ∣ Q from dvd_mul_right ..).trans hd
    exact (by decide : ¬ 19 ∣ 2) ((by decide : Nat.Prime 19).dvd_of_dvd_pow h19)
  obtain ⟨u,hu⟩ := divides k
  have he : a+b = Q*(2*(2^n*u)) := by
    change 2^(n+1)+2^(n+periodHalf k+1) = q k*(2*(2^n*u))
    rw [show n+periodHalf k+1=(n+1)+periodHalf k by omega,pow_add]
    calc
      _ = 2^(n+1)*(2^periodHalf k+1) := by ring
      _ = _ := by rw [hu,pow_succ]; ring
  have hmod : (a+b)%Q = 0 := Nat.mod_eq_zero_of_dvd ⟨_,he⟩
  have hcarry : Q ≤ a%Q + b%Q := by
    by_contra! h
    rw [Nat.add_mod,Nat.mod_eq_of_lt h] at hmod
    exact hnot (Nat.dvd_of_mod_eq_zero (by omega))
  have hsum := Nat.add_div_eq_of_le_mod_add_mod hcarry hQ
  rw [he,Nat.mul_div_cancel_left _ hQ] at hsum
  rw [digit_inv,digit_inv]
  change a/Q%2 + b/Q%2 = 1
  omega

private theorem binormal (k : ℕ) : simplyNormal (1/(q k : ℚ)) 2 := by
  intro d
  let h := periodHalf k
  let P (n : ℕ) := digit (1/(q k : ℚ)) 2 n = d.val
  have pair (n : ℕ) := binary_pair k n
  apply frequency P 0 (h+h) 2 (by dsimp [h,periodHalf]; positivity) (by decide)
  · intro n _
    have h₁ := pair n
    have h₂ := pair (n+h)
    dsimp [P]
    rw [← Nat.add_assoc]
    change digit _ 2 n + digit _ 2 (n+h) = 1 at h₁
    change digit _ 2 (n+h) + digit _ 2 (n+h+h) = 1 at h₂
    omega
  · simp only [Nat.zero_add]
    rw [Nat.count_add]
    have comp (t : ℕ) : Nat.count P t + Nat.count (fun j => P (h+j)) t = t := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.count_succ,Nat.count_succ (fun j => P (h+j))]
        have hp := pair t
        change digit _ 2 t + digit _ 2 (t+h) = 1 at hp
        have hd := d.isLt
        have hone : (if P t then 1 else 0) + (if P (h+t) then 1 else 0) = (1:ℕ) := by
          dsimp [P]
          rw [Nat.add_comm h t]
          split <;> split <;> omega
        omega
    have hc := comp h
    change 2 * (Nat.count P h + Nat.count (fun j => P (h+j)) h) = h+h
    omega

private def tern (n : ℕ) := 3^(n+1)/19%3
/-- Removing the initial ternary places gives the expansion of one nineteenth. -/
private theorem tern_eq (k j : ℕ) : digit (1/(q k : ℚ)) 3 (k+j) = tern j := by
  rw [digit_inv]
  unfold q tern
  rw [Nat.add_assoc,pow_add,Nat.mul_comm 19,Nat.mul_div_mul_left _ _ (by positivity)]
private theorem tern_period (j : ℕ) : tern (j+18) = tern j := by
  have he : 3^(j+18+1) ≡ 3^(j+1) [MOD 57] := by
    rw [show j+18+1=j+19 by omega,pow_add,pow_succ]
    exact Nat.ModEq.mul_left _ (by decide : 3^19 ≡ 3 [MOD 57])
  unfold tern
  rw [← Nat.mod_mul_right_div_self (3^(j+18+1)),← Nat.mod_mul_right_div_self (3^(j+1))]
  exact congrArg (· / 19) he
private theorem trinormal (k : ℕ) : simplyNormal (1/(q k : ℚ)) 3 := by
  intro d
  let P (n : ℕ) := digit (1/(q k : ℚ)) 3 n = d.val
  apply frequency P k 18 3 (by decide) (by decide)
  · intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    dsimp [P]
    rw [Nat.add_assoc,tern_eq,tern_eq,tern_period]
  · change 3 * Nat.count (fun j => digit (1/(q k : ℚ)) 3 (k+j) = d.val) 18 = 18
    simp_rw [tern_eq]
    fin_cases d <;> decide

end TwoBases
open TwoBases in
theorem OMA.solution : type_of% @OMA.S_mo_172483.main := by
  let x (k : ℕ) : ℚ := 1/(q k : ℚ)
  have hdec : StrictAnti x := by
    apply strictAnti_nat_of_succ_lt
    intro k
    apply one_div_lt_one_div_of_lt
    · dsimp [q]; positivity
    · exact_mod_cast (show q k < q (k+1) by dsimp [q]; rw [pow_succ]; nlinarith [Nat.one_le_pow k 3 (by decide)])
  apply (Set.infinite_range_of_injective hdec.injective).mono
  rintro _ ⟨k,rfl⟩
  refine ⟨by dsimp [x,q]; positivity,?_,2,3,by decide,by decide,by decide,binormal k,trinormal k⟩
  apply (div_lt_one (by dsimp [q]; positivity)).mpr
  dsimp [q]
  push_cast
  nlinarith [one_le_pow₀ (by norm_num : (1:ℚ) ≤ 3) (n := k)]
