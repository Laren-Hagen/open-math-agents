import OMAStatements.S_mo_206296
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

open Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace SlitDomain

private abbrev Plane := Fin 2 → ℝ
private def proj (i : Fin 2) : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i
private def sep (f g : ℝ → ℝ) (x : Plane) := f (x 0) * g (x 1)
private def part (i : Fin 2) (v : Plane → ℝ) (x : Plane) :=
  fderiv ℝ v x (Pi.single i 1)
private def lap (v : Plane → ℝ) (x : Plane) := ∑ i : Fin 2, part i (part i v) x

private theorem partials {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    part 0 (sep f g) = sep (deriv f) g ∧ part 1 (sep f g) = sep f (deriv g) := by
  have der (x : Plane) :=
    (((hf (x 0)).hasDerivAt.comp_hasFDerivAt x (proj 0).hasFDerivAt).mul
     ((hg (x 1)).hasDerivAt.comp_hasFDerivAt x (proj 1).hasFDerivAt)).fderiv
  constructor <;> funext x <;> unfold part sep <;>
    rw [show (fun x : Plane => f (x 0) * g (x 1)) =
       ((f ∘ proj 0) * (g ∘ proj 1)) from rfl,der] <;>
    simp [proj,mul_comm]

private theorem lap_sep {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    lap (sep f g) x = deriv (deriv f) (x 0) * g (x 1) + f (x 0) * deriv (deriv g) (x 1) := by
  have f' := hf.differentiable (by simp)
  have g' := hg.differentiable (by simp)
  have hh := partials f' g'
  simp only [lap,Fin.sum_univ_two,hh.1,hh.2,
    (partials ((hf.deriv' (n := ∞)).differentiable (by simp)) g').1,
    (partials f' ((hg.deriv' (n := ∞)).differentiable (by simp))).2,sep]

private theorem part_congr {x : Plane} {u v : Plane → ℝ} (h : u =ᶠ[𝓝 x] v) (i : Fin 2) :
    part i u =ᶠ[𝓝 x] part i v := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  exact congrArg (fun l : Plane →L[ℝ] ℝ => l (Pi.single i 1)) hz.fderiv_eq

private theorem lap_congr {x : Plane} {u v : Plane → ℝ} (h : u =ᶠ[𝓝 x] v) :
    lap u x = lap v x := by
  apply Finset.sum_congr rfl
  intro i _
  exact (part_congr (part_congr h i) i).eq_of_nhds


private def bump : ContDiffBump (1/2 : ℝ) := ⟨1/8,1/4, by norm_num, by norm_num⟩
private def q (s : ℝ) := s * (1 - s^2)^3
private def poly (s : ℝ) := -18 + 60*s^2 - 42*s^4
private theorem dq : deriv q = fun s => (1-s^2)^3 + s*(3*(1-s^2)^2*(-(2*s))) := by
    funext s
    unfold q
    convert ((hasDerivAt_id s).mul (((hasDerivAt_const s 1).sub ((hasDerivAt_id s).pow 2)).pow 3)).deriv using 1 <;> first | rfl | norm_num [Pi.sub_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,id_eq]
private theorem ddq : deriv (deriv q) = fun s => s * poly s := by
  rw [dq]
  funext s
  unfold poly
  have h1 := (hasDerivAt_const s 1).sub ((hasDerivAt_id s).pow 2)
  have h2 := (h1.pow 3).add ((hasDerivAt_id s).mul ((((h1.pow 2).const_mul 3).mul (((hasDerivAt_id s).const_mul 2).neg))))
  convert h2.deriv using 1 <;> first | rfl | (norm_num [Pi.sub_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,id_eq] <;> ring)

private def U : Set Plane := {x | x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo (-1) 1 ∧ (x 0 < 0 ∨ x 1 ≠ 0)}
private def u (x : Plane) := bump (x 0) * (|x 1| * (1 - (x 1)^2)^3)
private def L (x : Plane) := deriv (deriv (bump : ℝ → ℝ)) (x 0) * (|x 1| * (1 - (x 1)^2)^3) +
  bump (x 0) * (|x 1| * poly (x 1))

private theorem Uopen : IsOpen U :=
  ((isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((isOpen_Ioo.preimage (continuous_apply 1)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).union (isOpen_ne_fun (continuous_apply 1) continuous_const))))

private def box (a b c d : ℝ) : Set Plane := {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d}
private theorem boxConn (a b c d : ℝ) : IsPreconnected (box a b c d) := by
  apply Convex.isPreconnected
  exact ((convex_Ioo a b).linear_preimage (proj 0).toLinearMap).inter
    ((convex_Ioo c d).linear_preimage (proj 1).toLinearMap)

private theorem Uconn : IsPreconnected U := by
  have eq : U = (box (-1) 0 (-1) 1 ∪ box (-1) 1 0 1) ∪ box (-1) 1 (-1) 0 := by
    ext x
    simp only [U,box,mem_ofPred_eq,mem_union,mem_Ioo]
    grind
  rw [eq]
  apply IsPreconnected.union (x := (![(-1/2 : ℝ), -1/2] : Plane))
  · left
    norm_num [box]
  · norm_num [box]
  · apply IsPreconnected.union (x := (![(-1/2 : ℝ), 1/2] : Plane))
    · norm_num [box]
    · norm_num [box]
    · exact boxConn _ _ _ _
    · exact boxConn _ _ _ _
  · exact boxConn _ _ _ _

private theorem Ubd : Bornology.IsBounded U := by
  apply (show Bornology.IsBounded (Icc (fun _ : Fin 2 => (-1:ℝ)) (fun _ => 1)) from isCompact_Icc.isBounded).subset
  intro x hx
  obtain ⟨h0,h1,_⟩ := hx
  constructor <;> intro i <;> fin_cases i <;> first | exact h0.1.le | exact h0.2.le | exact h1.1.le | exact h1.2.le

private theorem bc : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff
private theorem qc : ContDiff ℝ ∞ q := by unfold q; fun_prop
private theorem uc : Continuous u := by
  have h : Continuous (fun x : Plane => bump (x 0)) := bc.continuous.comp (continuous_apply 0)
  unfold u
  fun_prop
private theorem Lc : Continuous L := by
  have hb2 : Continuous (deriv (deriv (bump : ℝ → ℝ))) := ((bc.deriv' (n := ∞)).deriv' (n := ∞)).continuous
  have hh := hb2.comp (continuous_apply (A := fun _ : Fin 2 => ℝ) 0)
  have h : Continuous (fun x : Plane => bump (x 0)) := bc.continuous.comp (continuous_apply 0)
  unfold L poly
  exact hh.mul (by fun_prop) |>.add (h.mul (by fun_prop))


private theorem offBump {s : ℝ} (hs : 1/4 < dist s (1/2 : ℝ)) :
    (bump : ℝ → ℝ) =ᶠ[𝓝 s] 0 := by
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hs] with t ht
  exact bump.zero_of_le_dist ht.le

private theorem pos_form {x : Plane} (hx : 0 < x 1) : u =ᶠ[𝓝 x] sep bump q := by
  filter_upwards [(isOpen_lt continuous_const (continuous_apply 1)).mem_nhds hx] with y hy
  simp [u,sep,q,abs_of_pos hy]

private theorem neg_form {x : Plane} (hx : x 1 < 0) : u =ᶠ[𝓝 x] sep bump (-q) := by
  filter_upwards [(isOpen_lt (continuous_apply 1) continuous_const).mem_nhds hx] with y hy
  simp [u,sep,q,abs_of_neg hy]

private theorem sdiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (sep bump g) :=
  (bc.comp (proj 0).contDiff).mul (hg.comp (proj 1).contDiff)

private theorem interior_data (x : Plane) (hx : x ∈ U) :
    ContDiffAt ℝ 2 u x ∧ L x = lap u x := by
  rcases lt_trichotomy (x 1) 0 with h | h | h
  · refine ⟨((sdiff qc.neg).of_le (m := 2) (by decide)).contDiffAt.congr_of_eventuallyEq (neg_form h),?_⟩
    rw [lap_congr (neg_form h),lap_sep (g := -q) bc qc.neg]
    have hn : deriv (-q) = -deriv q := deriv.neg'
    simp [L,hn,deriv.neg,ddq,abs_of_neg h,q]
  · have h0 : x 0 < 0 := hx.2.2.resolve_right (not_not_intro h)
    have hz := offBump (s := x 0) (by rw [Real.dist_eq,abs_of_neg (by linarith)]; linarith)
    have he : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [(continuous_apply 0).continuousAt.tendsto.eventually hz] with y hy
      simp [u,show bump (y 0) = 0 from hy]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he,?_⟩
    rw [lap_congr he]
    have hp (i : Fin 2) : part i (0 : Plane → ℝ) = 0 := by funext y; simp [part]
    simp [lap,hp,L,h]
  · refine ⟨((sdiff qc).of_le (m := 2) (by decide)).contDiffAt.congr_of_eventuallyEq (pos_form h),?_⟩
    rw [lap_congr (pos_form h),lap_sep bc qc]
    simp [L,ddq,abs_of_pos h,q]

private theorem boundary_data {x : Plane} (hx : x ∈ frontier U) : u x = 0 ∧ L x = 0 := by
  have hout : x ∉ U := by simpa [frontier, Uopen.interior_eq] using hx.2
  have hcl : x 1 ∈ Icc (-1:ℝ) 1 :=
    closure_minimal (t := (fun w : Plane => w 1) ⁻¹' Icc (-1:ℝ) 1) (fun y (hy : y ∈ U) => ⟨hy.2.1.1.le,hy.2.1.2.le⟩)
      (isClosed_Icc.preimage (continuous_apply 1)) hx.1
  by_cases hs : 1/4 < dist (x 0) (1/2 : ℝ)
  · have hz := offBump hs
    have hd := hz.deriv.deriv.eq_of_nhds
    simp [u,L,show bump (x 0) = 0 from hz.eq_of_nhds,hd]
  · have h0 : x 0 ∈ Ioo (-1:ℝ) 1 := by
      rw [Real.dist_eq,not_lt,abs_le] at hs
      constructor <;> linarith [hs.1,hs.2]
    have hy : x 1 = -1 ∨ x 1 = 0 ∨ x 1 = 1 := by
      by_contra! h
      exact hout ⟨h0,⟨lt_of_le_of_ne hcl.1 (Ne.symm h.1),lt_of_le_of_ne hcl.2 h.2.2⟩,Or.inr h.2.1⟩
    rcases hy with hy | hy | hy <;> norm_num [u,L,poly,hy]


private def line (s : ℝ) : Plane := ![1/2,s]
private theorem line_cont : Continuous line := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [line,continuous_const,continuous_id']

private theorem no_extension (D : Plane → (Plane →L[ℝ] ℝ))
    (hc : ContinuousOn D (closure U)) (hd : ∀ x ∈ U, D x = fderiv ℝ u x) : False := by
  let F := 𝓝[>] (0 : ℝ)
  have hr : ∀ᶠ s in F, 0 < s ∧ s < 1 := by
    exact (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and ((gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)
  have posMem : ∀ᶠ s in F, line s ∈ U := by
    filter_upwards [hr] with s hs
    simp [line,U]
    grind
  have negMem : ∀ᶠ s in F, line (-s) ∈ U := by
    filter_upwards [hr] with s hs
    simp [line,U]
    grind
  have tp : Tendsto line F (𝓝 (line 0)) := line_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have tn : Tendsto (fun s => line (-s)) F (𝓝 (line 0)) := by
    simpa [F,Function.comp_def] using (line_cont.comp continuous_neg).continuousAt (x := (0:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  have hcl := mem_closure_of_tendsto tp posMem
  let w : Fin 2 → ℝ := Pi.single 1 1
  have obs : Continuous (fun l : Plane →L[ℝ] ℝ => l w) := continuous_id.clm_apply continuous_const
  have limP := obs.continuousAt.tendsto.comp ((hc _ hcl).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tp,posMem.mono (fun _ h => subset_closure h)⟩))
  have limN := obs.continuousAt.tendsto.comp ((hc _ hcl).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tn,negMem.mono (fun _ h => subset_closure h)⟩))
  have bp : bump (1/2 : ℝ) = 1 := bump.eventuallyEq_one.eq_of_nhds
  simp only [one_div] at bp
  have posEq : (fun s => D (line s) w) =ᶠ[F] deriv q := by
    filter_upwards [hr,posMem] with s hs hm
    rw [hd _ hm]
    change part 1 u (line s) = _
    rw [(part_congr (pos_form (x := line s) hs.1) 1).eq_of_nhds,
      (partials (bc.differentiable (by simp)) (qc.differentiable (by simp))).2]
    simp [sep,line,bp]
  have negEq : (fun s => D (line (-s)) w) =ᶠ[F] (fun s => -deriv q (-s)) := by
    filter_upwards [hr,negMem] with s hs hm
    rw [hd _ hm]
    change part 1 u (line (-s)) = _
    rw [(part_congr (neg_form (x := line (-s)) (neg_lt_zero.mpr hs.1)) 1).eq_of_nhds,
      (partials (g := -q) (bc.differentiable (by simp)) (qc.neg.differentiable (by simp))).2]
    simp [sep,line,bp,deriv.neg]
  have one : deriv q 0 = 1 := by norm_num [dq]
  have hq := (qc.deriv' (n := ∞)).continuous
  have t1 : Tendsto (deriv q) F (𝓝 1) := one ▸ hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have tm1 : Tendsto (fun s => -deriv q (-s)) F (𝓝 (-1)) := by
    apply Filter.Tendsto.neg
    have ht : Tendsto (fun s : ℝ => -s) F (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto.mono_left (show F ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [one, Function.comp_def] using hq.continuousAt.tendsto.comp ht
  have e1 : D (line 0) w = 1 := tendsto_nhds_unique limP (t1.congr' posEq.symm)
  have e2 : D (line 0) w = -1 := tendsto_nhds_unique limN (tm1.congr' negEq.symm)
  linarith

end SlitDomain
open SlitDomain in
theorem OMA.solution : type_of% @OMA.S_mo_206296.main := by
  intro h
  obtain ⟨D,hc,hd⟩ := h 2 U u L Uconn Uopen Ubd uc.continuousOn
    (fun x hx => (interior_data x hx).1.contDiffWithinAt) Lc.continuousOn
    (fun x hx => (interior_data x hx).2) (fun _ hx => boundary_data hx)
  exact no_extension D hc hd
