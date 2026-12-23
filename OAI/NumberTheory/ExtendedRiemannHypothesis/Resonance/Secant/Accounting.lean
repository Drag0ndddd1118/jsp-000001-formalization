module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Budget
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Cone
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Axis
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.ApertureMass
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Transform
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Strip
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Integration for the two-cost comparison

We change variables (vertical reflection and scaling) so that the
conditioning cost cancels against part of the saving on the
completion side, and integrate a homogeneous majorant for their
sum plus the gain. This implements the crucial D₀ cancellation in
the manuscript without needing a symbol for D₀.

Use the two-cost comparison to get a lower bound for E(c(1+σ)). An affine
line which goes through this bound and the upper bound for E(c) also gives
a lower bound further right, by convexity.
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## Majorant estimate

The majorant only needs two errors relative to mirror data, near the
vertical and the diagonal. The latter costs O(c²): this precision is
possible because the excess here is itself O(c).
-/

private lemma continuous_major : Continuous (major p) := by
  unfold major wall
  fun_prop

private lemma major_smul (r : ℝ) (hr : 0 < r) (P : Plane) :
    major p (r • P) = r * major p P := by
  simp only [major, wall, PiLp.smul_apply, smul_eq_mul,
    mul_max_of_nonneg _ _ hr.le, mul_sub, mul_zero]
  rw [mul_left_comm (-p.W), mul_left_comm (2 * p.c)]

private def cone : Set Plane := {P | 0 < P 0} ∩ {P | P 0 < P 1}
private def mirrorTerm := cone.indicator (fun P => P 1 - P 0)
private def vert : Set Plane := {P | |P 0| ≤ 2 / p.W}
private def diag : Set Plane := {P | |P 0 - P 1| ≤ 2 * p.c}

private lemma strip_est {P : Plane} (hP : ‖P‖ = 1) :
    major p P ≤ mirrorTerm P + ((vert p).indicator (fun _ => 2) P +
      (diag p).indicator (fun _ => 2 * p.c) P) := by
  have hs := abs_le.mp ((P.norm_apply_le 0).trans_eq hP)
  have hr := abs_le.mp ((P.norm_apply_le 1).trans_eq hP)
  have hm : 0 ≤ mirrorTerm P :=
    Set.indicator_nonneg (fun _ h => sub_nonneg.mpr h.2.le) _
  have hm' (h : 0 < P 0) : P 1 - P 0 ≤ mirrorTerm P := by
    rcases le_or_gt (P 1) (P 0) with e | e
    · exact le_trans (sub_nonpos.mpr e) hm
    · rw [mirrorTerm, Set.indicator_of_mem (show P ∈ cone from ⟨h, e⟩)]
  have hc : 0 ≤ 2 * p.c := by have := p.c_pos; positivity
  have hv : 0 ≤ (vert p).indicator (fun _ => (2 : ℝ)) P :=
    Set.indicator_nonneg (fun _ _ => by norm_num) _
  have hd : 0 ≤ (diag p).indicator (fun _ => 2 * p.c) P :=
    Set.indicator_nonneg (fun _ _ => hc) _
  refine max_le ?_ (max_le ?_ (add_nonneg hm (add_nonneg hv hd)))
  · -- Exceeding mirror with the first term forces the vertical strip.
    rcases le_or_gt (P 1 - P 0 - wall p P) (mirrorTerm P) with h | h
    · exact h.trans (le_add_of_nonneg_right (add_nonneg hv hd))
    have hw := wall_nonneg p (P := P)
    have hx : P ∈ vert p := by
      have hn : P 0 ≤ 0 := le_of_not_gt fun he =>
        h.not_ge ((sub_le_self _ hw).trans (hm' he))
      rw [vert, Set.mem_ofPred, abs_of_nonpos hn, le_div_iff₀ p.W_pos]
      have : -p.W * P 0 ≤ wall p P := le_max_left _ _
      linarith only [this, h, hm, hr.2, hs.1]
    rw [Set.indicator_of_mem hx]
    linarith only [hm, hr.2, hs.1, hw, hd]
  · -- Likewise for the diagonal.
    rcases le_or_gt (2 * p.c * P 0 - max (P 0 - P 1) 0) (mirrorTerm P) with h | h
    · exact h.trans (le_add_of_nonneg_right (add_nonneg hv hd))
    have hn := le_max_right (P 0 - P 1) 0
    have hb := mul_le_of_le_one_right hc hs.2
    have hx : P ∈ diag p := by
      have hs0 : 0 < P 0 := pos_of_mul_pos_right (by linarith only [h, hm, hn]) hc
      rw [diag, Set.mem_ofPred]
      exact abs_le.mpr ⟨by linarith only [h, hb, hn, hm' hs0],
        by linarith only [h, hb, hm, le_max_left (P 0 - P 1) 0]⟩
    rw [Set.indicator_of_mem hx]
    linarith only [hm, hb, hn, hv]

private lemma major_est :
    (∫ P, major p P ∂angular) ≤ coneIntegral + (16 / p.W + 16 * p.c ^ 2) := by
  have mv : MeasurableSet (vert p) := measurableSet_le (by fun_prop) measurable_const
  have md : MeasurableSet (diag p) := measurableSet_le (by fun_prop) measurable_const
  have mc : MeasurableSet cone := (measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))
  have im : Integrable mirrorTerm angular :=
    (Continuous.integrable_angular (by fun_prop)).indicator mc
  have iv := (integrable_const (μ := angular) (2 : ℝ)).indicator mv
  have idg := (integrable_const (μ := angular) (2 * p.c)).indicator md
  refine (integral_mono_ae (continuous_major p).integrable_angular
    (im.add (iv.add idg)) (ae_norm_angular.mono fun _ h => strip_est p h)).trans ?_
  rw [integral_add' im (iv.add idg), integral_add' iv idg, mirrorTerm,
    integral_indicator mc, integral_indicator mv, integral_indicator md,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · have hw := p.W_pos
    have : angular.real (vert p) ≤ 4 * (2 / p.W) := by
      simpa [vert] using angular_real_strip_le (v := axis) (by simp)
        (a := 2 / p.W) (by positivity)
    rw [div_eq_mul_inv] at this ⊢
    linarith only [this]
  · have hc : 0 ≤ 2 * p.c := by have := p.c_pos; positivity
    have : angular.real (diag p) ≤ 4 * (2 * p.c) := by
      let v : Plane := !₂[1, -1]
      have hv : 1 ≤ ‖v‖ := by simpa [v] using v.norm_apply_le 0
      simpa [diag, plane_inner, v, sub_eq_add_neg] using angular_real_strip_le hv hc
    linarith only [mul_le_mul_of_nonneg_right this hc]

/-! ## Cancellation and gain -/

public lemma measurable_yWall : Measurable (yWall p) := by
  unfold yWall
  fun_prop

private lemma measurable_reclaim : Measurable (reclaim p) := by
  apply Continuous.measurable
  unfold reclaim baseline
  fun_prop

private lemma continuous_rho : Continuous (rho p) := by
  unfold rho
  fun_prop

private lemma measurable_target : MeasurableSet (target p) :=
  ((continuous_rho p).measurable measurableSet_Icc).inter measurableSet_aperture

public lemma measurable_depth : Measurable (depth p) :=
  .add (.add (by unfold wall; fun_prop) (measurable_reclaim p))
    (.indicator (by fun_prop) (measurable_target p))

open Reflection.Mirror in
private lemma cancellation :
    (∫ P in shell p, reclaim p P ∂radial) = ∫ P, bill p P ∂radial := by
  have h := kpos p
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun P hn =>
    by_contradiction fun ne => hn (reclaim_support p ne)),
    ← integral_rescale_radial (bill p) h, ← integral_comp_radial
      (fun x => p.k * bill p ((p.k : ℝ)⁻¹ • x)) reflY]
  refine integral_congr_ae (.of_forall fun P => ?_)
  simp only [bill, seed, yWall, PiLp.smul_apply, reflY_zero, reflY_one, smul_eq_mul,
    mul_max_of_nonneg _ _ h.le, mul_sub, mul_add, mul_zero, mul_inv_cancel_left₀ h.ne']
  rw [mul_left_comm (p.k : ℝ) (-p.T), mul_inv_cancel_left₀ h.ne',
    reclaim, baseline, div_eq_inv_mul, mul_comm p.c (p.k : ℝ), mul_assoc,
    neg_mul, sub_neg_eq_add, add_comm (-(p.T * _))]
  simp only [sub_eq_add_neg]

private def slope : ℝ :=
  beta p * (Real.log (q - 2 * p.eta) - Real.log (1 + 2 * p.eta))

private lemma rho_zero {P : Plane} (h : rho p P ≤ 0) : P = 0 :=
  by_contradiction fun ne => (rho_pos p ne).not_ge h

private lemma gain_integral :
    IntegrableOn (gain p) (shell p) radial ∧
    (∫ P in shell p, gain p P ∂radial) = p.c * p.sigma * (apertureMass * slope p) := by
  have ma := measurableSet_aperture
  let f := aperture.indicator (fun P => p.c * p.sigma * beta p * P 0)
  have gain_eq : gain p = (rho p ⁻¹' band p).indicator f :=
    (Set.indicator_indicator ..).symm
  have mf : Measurable f := .indicator (by fun_prop) ma
  have ii : Integrable f angular :=
    (Continuous.integrable_angular (by fun_prop)).indicator ma
  have hh (r : ℝ) (hr : 0 < r) (P : Plane) : f (r • P) = r * f P := by
    classical
    have hap : r • P ∈ aperture ↔ P ∈ aperture := by
      simp only [aperture, Set.mem_ofPred, PiLp.smul_apply, smul_eq_mul]
      rw [mul_pos_iff_of_pos_left hr, mul_left_comm 2, mul_left_comm 3,
        mul_le_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr]
    simp [f, Set.indicator_apply, hap, mul_ite, mul_left_comm r]
  have hz (P : Plane) (h : rho p P ≤ 0) : f P = 0 := by
    rw [rho_zero p h]
    exact Set.indicator_of_notMem (fun h => (lt_irrefl 0) h.1) _
  have ms : MeasurableSet (rho p ⁻¹' band p) := (continuous_rho p).measurable measurableSet_Icc
  obtain ⟨hi, he⟩ := shell_integral_of_integrable (by linarith [p.eta_pos]) (endpoints p)
    (continuous_rho p).measurable mf ii (fun r hr => rho_smul p r hr.le) hh hz
  rw [gain_eq]
  constructor
  · exact ((integrable_indicator_iff ms).mpr hi).integrableOn
  · rw [setIntegral_indicator ms, shell, Set.inter_eq_right.mpr
      (Set.preimage_mono (band_subset p)), band, he]
    unfold f slope apertureMass
    rw [integral_indicator ma, integral_const_mul]
    ring

/-! ## Combining -/

/-- Bound for conditioning cost increment, per lane. -/
@[expose] public def charge : ℝ := ∫ P, bill p P ∂radial

/-- Allowance per lane for completion to an exact copy. Like `charge` this matches
the integrals (ordinary Lean Bochner integrals) in the probe-rule hypotheses.
Here we only need an upper bound, so e.g. won't repeat an integrability
check for the completion deficit itself; note it's nonnegative measurable
and we give an integrable majorant. -/
@[expose] public def finish : ℝ := ∫ P in shell p, deficit p P ∂radial

private lemma account :
    finish p ≤ Real.log q * (coneIntegral + (16 / p.W + 16 * p.c ^ 2)) -
      (charge p + p.c * p.sigma * (apertureMass * slope p)) := by
  have hz (P : Plane) (h : rho p P ≤ 0) : major p P = 0 := by
    rw [rho_zero p h]
    simp [major, wall]
  obtain ⟨im, hm⟩ := shell_integral zero_lt_one (qone p)
    (continuous_rho p) (continuous_major p) (fun r hr => rho_smul p r hr.le) (major_smul p) hz
  change Integrable (major p) (radial.restrict (shell p)) at im
  obtain ⟨ig, hg⟩ := gain_integral p
  have ir : Integrable (reclaim p) (radial.restrict (shell p)) :=
    im.mono_nonneg (measurable_reclaim p).aestronglyMeasurable
      (.of_forall fun _ => reclaim_nonneg p)
      (.of_forall fun _ => (le_add_of_nonneg_right (gain_nonneg p)).trans (reclaim_gain_le p))
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    (im.sub (ir.add ig)) (.of_forall (deficit_le p))).trans ?_
  rw [integral_sub' im (ir.add ig), integral_add' ir ig, cancellation p, hg, shell, hm,
    Real.log_one, sub_zero]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (major_est p) (Real.log_nonneg (qone p))) le_rfl

/-! ## Price secant -/

private lemma slope_est (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    Real.log q - slope p ≤ p.B⁻¹ / 4 := by
  -- Trimming losses for the log integral.
  have e := endpoints p
  have he := p.eta_pos
  have hp : 0 < (q : ℝ) - 2 * p.eta := by linarith
  have h₁ : Real.log q - Real.log (q - 2 * p.eta) ≤ 2 * p.eta := by
    have hq : 0 < (q : ℝ) := by linarith
    rw [← Real.log_div hq.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith
  have h₂ : Real.log (1 + 2 * p.eta) ≤ 2 * p.eta := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * p.eta by positivity)
  calc
    _ = 3 * q * p.eta * Real.log q + beta p *
        (Real.log q - Real.log (q - 2 * p.eta) + Real.log (1 + 2 * p.eta)) := by
      unfold slope beta; ring
    _ ≤ 3 * q * p.eta * Real.log q + 1 * (4 * p.eta) := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (by linarith) (beta_nonneg p)).trans
        (mul_le_mul_of_nonneg_right (beta_le p) (by positivity)))
    _ ≤ _ := by exact (
Classical.byContradiction
  fun
    (h :
      ¬(3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
            (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹) ≤
          (Params.B p)⁻¹ / (4 : ℝ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 15484204));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false
        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * (↑q : ℝ)))
      _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false
        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
      _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ))) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((1000 : ℝ) * (↑q : ℝ) ^ (2 : ℕ)))
      _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false
        ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
          (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)))
      _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
      _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((↑q : ℝ) ^ (2 : ℕ))) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1000) (nat_lit 1))
      _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1) (nat_lit 4)) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 4) (nat_lit 1)) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p14;
  let _p16 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
      _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))) _p17;
  let _p19 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 125) (nat_lit 1))
      _p18;
  let _p20 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) _p19;
  let _p21 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))⁻¹) _p20;
  let _p22 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))) _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.full _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.atomP _p30;
  let _p42 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑q : ℝ) ^ (2 : ℕ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4004));
  let _p43 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑q : ℝ) ^ (2 : ℕ)) _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.full _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.full _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.tail _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.atomP _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.atomP _p52;
  let _p57 := Transcendence.Arith.Scl.Pack.atomM _p29;
  let _p58 := Transcendence.Arith.Scl.Pack.atomP _p29;
  let _p59 := Transcendence.Arith.Scl.Pack.atomM _p52;
  let _p60 := Transcendence.Arith.Scl.Pack.atomM _p25;
  let _p61 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p62 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.full _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.tail _p63;
  let _p65 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 676));
  let _p66 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p65;
  let _p67 := Transcendence.Arith.Scl.Pack.full _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.tail _p67;
  let _p69 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p70 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p)⁻¹ _p69;
  let _p71 := Transcendence.Arith.Scl.Pack.full _p70;
  let _p72 := Transcendence.Arith.Scl.Pack.tail _p71;
  let _p73 := Transcendence.Arith.Scl.Pack.atomP _p34;
  let _p74 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * (↑q : ℝ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 980));
  let _p75 := Transcendence.Arith.Scl.Pack.Slots.cons ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹) _p74;
  let _p76 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (2 : ℕ))⁻¹ _p75;
  let _p77 := Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p)⁻¹ * (4 : ℝ)⁻¹) _p76;
  let _p78 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
        (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
      _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p)⁻¹ _p78;
  let _p80 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ)) _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)) _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.full _p81;
  let _p83 := Transcendence.Arith.Scl.Pack.tail _p82;
  let _p84 := Transcendence.Arith.Scl.Pack.tail _p83;
  let _p85 := Transcendence.Arith.Scl.Pack.tail _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.atomP _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.tail _p85;
  let _p88 := Transcendence.Arith.Scl.Pack.tail _p87;
  let _p89 := Transcendence.Arith.Scl.Pack.tail _p88;
  let _p90 := Transcendence.Arith.Scl.Pack.tail _p89;
  let _p91 := Transcendence.Arith.Scl.Pack.atomP _p88;
  let _p92 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 430276));
  let _p93 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹) _p92;
  let _p94 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p93;
  let _p95 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p94;
  let _p96 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p95;
  let _p97 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
      _p96;
  let _p98 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ))) _p97;
  let _p99 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) _p98;
  let _p100 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))⁻¹) _p99;
  let _p101 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))) _p100;
  let _p102 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
      _p101;
  let _p103 := Transcendence.Arith.Scl.Pack.full _p102;
  let _p104 := Transcendence.Arith.Scl.Pack.tail _p103;
  let _p105 := Transcendence.Arith.Scl.Pack.tail _p104;
  let _p106 := Transcendence.Arith.Scl.Pack.tail _p105;
  let _p107 := Transcendence.Arith.Scl.Pack.tail _p106;
  let _p108 := Transcendence.Arith.Scl.Pack.tail _p107;
  let _p109 := Transcendence.Arith.Scl.Pack.tail _p108;
  let _p110 := Transcendence.Arith.Scl.Pack.tail _p109;
  let _p111 := Transcendence.Arith.Scl.Pack.atomP _p110;
  let _p112 := Transcendence.Arith.Scl.Pack.tail _p110;
  let _p113 := Transcendence.Arith.Scl.Pack.tail _p112;
  let _p114 := Transcendence.Arith.Scl.Pack.atomM _p110;
  let _p115 := Transcendence.Arith.Scl.Pack.tail _p113;
  let _p116 := Transcendence.Arith.Scl.Pack.atomP _p112;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63999)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.Rules.L false ((1000 : ℝ) * (↑q : ℝ) ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L false (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p40) _p41
                (Transcendence.Arith.Scl.liftLe false ((1000 : ℝ) * (↑q : ℝ) ^ (2 : ℕ)) (Params.B p) hB
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    ((1000 : ℝ) * (↑q : ℝ) ^ (2 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                    (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero ((↑q : ℝ) ^ (2 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43))
                          (Transcendence.Arith.Scl.Pack.atomP _p44)
                          ((Transcendence.Arith.Scl.Rules.npowLit false (↑q : ℝ) (2 : ℕ) (Eq.refl true)).2.1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                                (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                      (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                      (Transcendence.Arith.Scl.Pack.atomM _p49))
                                    (Transcendence.Arith.Scl.Pack.atomP _p48)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                      (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) ((↑q : ℝ) ^ (2 : ℕ)))
                        ((1000 : ℝ) * (↑q : ℝ) ^ (2 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM ((↑q : ℝ) ^ (2 : ℕ)) (nat_lit 1000)
                          (Transcendence.Arith.Scl.Pack.atomM _p44))
                        (Transcendence.Arith.Scl.Pack.atomP _p45)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑q : ℝ) ^ (2 : ℕ))
                          ((↑q : ℝ) ^ (2 : ℕ)) false (nat_lit 1000) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) ((↑q : ℝ) ^ (2 : ℕ)) false (nat_lit 1000)
                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 304350)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p22)) _p55
                  Transcendence.Arith.Scl.Rules.one_rule))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7378)
                (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69) (Transcendence.Arith.Scl.Pack.atomM _p54))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) _p56)
                  Transcendence.Arith.Scl.Rules.log_two_false.1))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63999)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                (Transcendence.Arith.Scl.Rules.L false ((↑q : ℝ) ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (nat_lit 2)
                  (Transcendence.Arith.Scl.Pack.atomM _p34))
                (Transcendence.Arith.Scl.Pack.atomP _p36)
                (Transcendence.Arith.Scl.Rules.npowLit false (↑q : ℝ) (2 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 102399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p41)
                  (Transcendence.Arith.Scl.Pack.atomP _p32)
                  (Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 102399)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p24) (Transcendence.Arith.Scl.Pack.atomM _p23)
                  (Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (2 : ℕ))).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 102399)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (Params.B p)) (nat_lit 2)
                  (Transcendence.Arith.Scl.Pack.atomM _p30))
                (Transcendence.Arith.Scl.Pack.atomP _p23)
                (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (2 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 38399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p37)
                  (Transcendence.Arith.Scl.Pack.atomP _p50)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit false ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                    (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 38399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) (nat_lit 4) _p57)
                    (Transcendence.Arith.Scl.Pack.atomM _p28))
                  (Transcendence.Arith.Scl.Pack.atomP _p37)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct false (nat_lit 10000) (nat_lit 4) (nat_lit 2)
                    (nat_lit 625) (Eq.refl true) (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63999)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 125) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1000) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 125) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) (nat_lit 3) _p57)
                  (Transcendence.Arith.Scl.Pack.atomM _p26))
                (Transcendence.Arith.Scl.Pack.atomP _p35)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct false (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 102399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 4) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1) (nat_lit 4))
                  (Transcendence.Arith.Scl.Pack.negM
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 4) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.atomP _p31))
                  (Transcendence.Arith.Scl.Pack.atomP _p33)
                  (Transcendence.Arith.Scl.Rules.Scale.Kinv false (nat_lit 4))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 102399)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 4) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p31) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p58)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 4) (nat_lit 2) (nat_lit 2)
                    (Eq.refl true))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 140799)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p59 _p58
                (Transcendence.Arith.Scl.Rules.Scale.K2 false)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 38399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) (nat_lit 4) _p60)
                  (Transcendence.Arith.Scl.Pack.atomP _p28)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 625) (nat_lit 4) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63999)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 125) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) (nat_lit 3) _p60)
                  (Transcendence.Arith.Scl.Pack.atomP _p26)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 125) (nat_lit 3) (nat_lit 5)
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1349)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 594) _p59)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p25))
                (Transcendence.Arith.Scl.Rules.Scale.enclose false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 38399)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p50) _p41
                  (Transcendence.Arith.Scl.liftLe false ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p62))
                      (Transcendence.Arith.Scl.Pack.atomM _p63) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p62))
                            (Transcendence.Arith.Scl.Pack.atomP _p64) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                            (Transcendence.Arith.Scl.Pack.atomM _p64))
                          (Transcendence.Arith.Scl.Pack.atomP _p63)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 102399)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L false
                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.Pack.atomM _p51)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p27)
                    (Transcendence.Arith.Scl.Pack.atomP _p24))
                  ((Transcendence.Arith.Scl.Rules.mul_rules false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                            (Params.B p ^ (2 : ℕ))⁻¹).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                          (Params.B p ^ (2 : ℕ))⁻¹).1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p66))
                          (Transcendence.Arith.Scl.Pack.atomM _p67) (nat_lit 99)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p66))
                                (Transcendence.Arith.Scl.Pack.atomP _p68)
                                (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  Transcendence.Arith.Scl.Rules.one_rule)))
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                (Transcendence.Arith.Scl.Pack.atomM _p68))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                (Transcendence.Arith.Scl.Pack.atomP _p67))
                              Transcendence.Arith.Scl.Rules.log_two_false.1))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                          (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                            (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                  (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                  (Transcendence.Arith.Scl.Pack.atomM _p49))
                                (Transcendence.Arith.Scl.Pack.atomP _p48)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                  (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                            (Eq.refl true))))
                      ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (2 : ℕ))).2.1
                        ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (2 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                            (Params.B p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p62))
                              (Transcendence.Arith.Scl.Pack.atomM _p63) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p62))
                                    (Transcendence.Arith.Scl.Pack.atomP _p64) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p64))
                                  (Transcendence.Arith.Scl.Pack.atomP _p63)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                    (nat_lit 10000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                              (Eq.refl true))
                            (Params.B_ge p)))))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63999)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false ((↑q : ℝ) ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1000) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.L false ((1000 : ℝ) * (↑q : ℝ) ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L false ((↑q : ℝ) ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.atomM _p36) (Transcendence.Arith.Scl.Pack.atomM _p35))
                (Transcendence.Arith.Scl.Pack.atomP _p40)
                ((Transcendence.Arith.Scl.Rules.Scale.lift false ((1000 : ℝ) * (↑q : ℝ) ^ (2 : ℕ)) ((↑q : ℝ) ^ (2 : ℕ))
                      false (nat_lit 1000) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) ((↑q : ℝ) ^ (2 : ℕ)) false (nat_lit 1000)
                        (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))
                      (Eq.refl true)).1
                  ((Transcendence.Arith.Scl.Rules.npowLit false (↑q : ℝ) (2 : ℕ) (Eq.refl true)).2.1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                        (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                              (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p49))
                            (Transcendence.Arith.Scl.Pack.atomP _p48)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 102399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1) (nat_lit 4)))
                  (Transcendence.Arith.Scl.Rules.L false ((Params.B p)⁻¹ * (4 : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1) (nat_lit 4))
                    (Transcendence.Arith.Scl.Pack.atomM _p32) (Transcendence.Arith.Scl.Pack.atomM _p33))
                  (Transcendence.Arith.Scl.Pack.atomP _p39)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift false ((Params.B p)⁻¹ * (4 : ℝ)⁻¹) (Params.B p)⁻¹ false
                        (nat_lit 1) (nat_lit 4)
                        (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p)⁻¹ (4 : ℝ)⁻¹ false (nat_lit 1)
                          (nat_lit 4)
                          (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))
                        (Eq.refl true)).1
                    ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                        (Params.B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p62))
                          (Transcendence.Arith.Scl.Pack.atomM _p63) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p62))
                                (Transcendence.Arith.Scl.Pack.atomP _p64) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p64))
                              (Transcendence.Arith.Scl.Pack.atomP _p63)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (Params.B_ge p))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 102399)
                (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L false ((Params.B p)⁻¹ * (4 : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Rules.L false
                    ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                      (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)))
                  (Transcendence.Arith.Scl.Pack.atomM _p39) (Transcendence.Arith.Scl.Pack.atomP _p38)
                  (Transcendence.Arith.Scl.liftLt false ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                    ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                      (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                    (Transcendence.Arith.Scl.Asym.realNLe
                      ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                        (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                      ((Params.B p)⁻¹ / (4 : ℝ)) h)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p70))
                      (Transcendence.Arith.Scl.Pack.atomM _p72) (nat_lit 3)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (Params.B p)⁻¹
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p70))
                          (Transcendence.Arith.Scl.Pack.atomP _p71)
                          ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).2.1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                              (Params.B p)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p62))
                                (Transcendence.Arith.Scl.Pack.atomM _p63) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p62))
                                      (Transcendence.Arith.Scl.Pack.atomP _p64) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p64))
                                    (Transcendence.Arith.Scl.Pack.atomP _p63)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                      (nat_lit 10000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                (Eq.refl true))
                              (Params.B_ge p))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p)⁻¹
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((Params.B p)⁻¹ * (4 : ℝ)⁻¹))
                          (Transcendence.Arith.Scl.Pack.atomM _p71)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomP _p72))
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p)⁻¹ * (4 : ℝ)⁻¹) (Params.B p)⁻¹ false
                            (nat_lit 1) (nat_lit 3)
                            (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p)⁻¹ (4 : ℝ)⁻¹ false (nat_lit 1)
                              (nat_lit 4)
                              (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                      (Eq.refl true)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 102399)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L false
                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * (↑q : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L false
                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                (Transcendence.Arith.Scl.Pack.atomM _p53)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p51) _p73)
                ((Transcendence.Arith.Scl.Rules.mul_rules false
                                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)
                                          (↑q : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                  ((Transcendence.Arith.Scl.Rules.mul_rules false
                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹) (↑q : ℝ)).1
                    ((Transcendence.Arith.Scl.Rules.mul_rules false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                          (Params.B p ^ (2 : ℕ))⁻¹).1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p66))
                          (Transcendence.Arith.Scl.Pack.atomM _p67) (nat_lit 99)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p66))
                                (Transcendence.Arith.Scl.Pack.atomP _p68)
                                (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  Transcendence.Arith.Scl.Rules.one_rule)))
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                (Transcendence.Arith.Scl.Pack.atomM _p68))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                (Transcendence.Arith.Scl.Pack.atomP _p67))
                              Transcendence.Arith.Scl.Rules.log_two_false.1))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                          (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                            (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                  (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                  (Transcendence.Arith.Scl.Pack.atomM _p49))
                                (Transcendence.Arith.Scl.Pack.atomP _p48)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                  (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                            (Eq.refl true))))
                      ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (2 : ℕ))).2.1
                        ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (2 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                            (Params.B p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p62))
                              (Transcendence.Arith.Scl.Pack.atomM _p63) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p62))
                                    (Transcendence.Arith.Scl.Pack.atomP _p64) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p64))
                                  (Transcendence.Arith.Scl.Pack.atomP _p63)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                    (nat_lit 10000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                              (Eq.refl true))
                            (Params.B_ge p)))))
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                        (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                              (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p49))
                            (Transcendence.Arith.Scl.Pack.atomP _p48)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 102399)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L false
                    ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                      (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L false
                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * (↑q : ℝ)))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p38)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p53)
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p56))
                  (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 2)
                    ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                      (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * (↑q : ℝ))
                    (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                      ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                        (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                      (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                        ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p70))
                          (Transcendence.Arith.Scl.Pack.atomM _p72) (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (Params.B p)⁻¹
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p70))
                              (Transcendence.Arith.Scl.Pack.atomP _p71)
                              ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p62))
                                    (Transcendence.Arith.Scl.Pack.atomM _p63) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p62))
                                          (Transcendence.Arith.Scl.Pack.atomP _p64)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                        ((10 : ℝ) ^ (4 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p64))
                                        (Transcendence.Arith.Scl.Pack.atomP _p63)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                          (nat_lit 10000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (Params.B_ge p))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p)⁻¹
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((Params.B p)⁻¹ * (4 : ℝ)⁻¹))
                              (Transcendence.Arith.Scl.Pack.atomM _p71)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                (Transcendence.Arith.Scl.Pack.atomP _p72))
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p)⁻¹ * (4 : ℝ)⁻¹) (Params.B p)⁻¹
                                false (nat_lit 1) (nat_lit 3)
                                (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p)⁻¹ (4 : ℝ)⁻¹ false (nat_lit 1)
                                  (nat_lit 4)
                                  (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                          (Eq.refl true)))
                      (Transcendence.Arith.Scl.Asym.realNLe
                        ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                          (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                        ((Params.B p)⁻¹ / (4 : ℝ)) h))
                    (Transcendence.Arith.Scl.Pack.concludeLE
                      ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                        (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * (↑q : ℝ)))
                      _p86
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * (↑q : ℝ))
                        (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p90))
                      (nat_lit 11)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                              (Transcendence.Arith.Scl.Pack.ofLT ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                                ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                                  (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.Pack.atomM _p87) _p86
                                (Transcendence.Arith.Scl.Asym.realNLe
                                  ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                                    (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                                  ((Params.B p)⁻¹ / (4 : ℝ)) h)))
                            (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p)⁻¹
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((Params.B p)⁻¹ * (4 : ℝ)⁻¹))
                              (Transcendence.Arith.Scl.Pack.atomM _p84)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                (Transcendence.Arith.Scl.Pack.atomP _p87))
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p)⁻¹ * (4 : ℝ)⁻¹) (Params.B p)⁻¹
                                false (nat_lit 1) (nat_lit 3)
                                (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p)⁻¹ (4 : ℝ)⁻¹ false (nat_lit 1)
                                  (nat_lit 4)
                                  (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                              (Transcendence.Arith.Scl.Pack.ofEq
                                ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ) +
                                  (1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.RealTerm.add
                                  ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ))
                                  ((1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)))
                                (Transcendence.Arith.Scl.Pack.atomM _p85)
                                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p83)
                                  (Transcendence.Arith.Scl.Pack.atomP _p82))
                                (Transcendence.Arith.Scl.Rules.add_rule
                                  ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ))
                                  ((1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)))))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                              (Transcendence.Arith.Scl.Pack.ofEq ((1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹))
                                ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹) (Transcendence.Arith.Scl.Pack.atomM _p82)
                                (Transcendence.Arith.Scl.Pack.atomP _p89)
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((1 : ℝ) * ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)) ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)
                                  false (nat_lit 1) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)
                                    false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                              (Transcendence.Arith.Scl.Pack.ofEq ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (Params.B p ^ (2 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.Pack.atomM _p89)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p91)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((4 : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)
                                  (Params.B p ^ (2 : ℕ))⁻¹ false (nat_lit 4) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (4 : ℝ) (Params.B p ^ (2 : ℕ))⁻¹ false
                                    (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                              (Transcendence.Arith.Scl.Pack.ofEq
                                ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ *
                                    (↑q : ℝ)))
                                (Transcendence.Arith.Scl.Pack.atomM _p83)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3)
                                  (Transcendence.Arith.Scl.Pack.atomP _p90))
                                (Transcendence.Arith.Scl.Monomial.Proof.dist
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)
                                  ((3 : ℝ) * (↑q : ℝ)) (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (↑q : ℝ))
                                  ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ *
                                      (↑q : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.join
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ *
                                      ((3 : ℝ) * (↑q : ℝ)))
                                    ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ * Real.log (↑q : ℝ))
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      ((3 : ℝ) * (↑q : ℝ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ))))
                                    (Transcendence.Arith.Scl.Monomial.Proof.merge
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)
                                      ((3 : ℝ) * (↑q : ℝ))
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                        ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)))
                                      ((3 : ℝ) * (↑q : ℝ) * (1 : ℝ))
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                        ((3 : ℝ) * (↑q : ℝ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.merge
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (Params.B p ^ (2 : ℕ))⁻¹
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (1 : ℝ))
                                        ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ))
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                          ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single
                                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single (Params.B p ^ (2 : ℕ))⁻¹)
                                        (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (1 : ℝ)
                                          ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)) ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ))
                                          (Transcendence.Arith.Scl.Monomial.Proof.left
                                            ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.single ((3 : ℝ) * (↑q : ℝ)))
                                      (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                        ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)) ((3 : ℝ) * (↑q : ℝ) * (1 : ℝ))
                                        ((3 : ℝ) * (↑q : ℝ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.takeR ((3 : ℝ) * (↑q : ℝ))
                                          ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)) (1 : ℝ)
                                          ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ))
                                          (Transcendence.Arith.Scl.Monomial.Proof.right
                                            ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ))))))
                                    (Transcendence.Arith.Scl.Monomial.Proof.merge
                                      ((3 : ℝ) * (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                      ((3 : ℝ) * (↑q : ℝ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)))
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (1 : ℝ))
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                        ((3 : ℝ) * (↑q : ℝ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.merge ((3 : ℝ) * (↑q : ℝ))
                                        (Params.B p ^ (2 : ℕ))⁻¹ ((3 : ℝ) * (↑q : ℝ) * (1 : ℝ))
                                        ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ))
                                        ((3 : ℝ) * (↑q : ℝ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single ((3 : ℝ) * (↑q : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single (Params.B p ^ (2 : ℕ))⁻¹)
                                        (Transcendence.Arith.Scl.Monomial.Proof.takeL ((3 : ℝ) * (↑q : ℝ)) (1 : ℝ)
                                          ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)) ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ))
                                          (Transcendence.Arith.Scl.Monomial.Proof.left
                                            ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.single
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                                      (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                        ((3 : ℝ) * (↑q : ℝ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ))) (1 : ℝ)
                                        ((3 : ℝ) * (↑q : ℝ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.right
                                          ((3 : ℝ) * (↑q : ℝ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (1 : ℝ)))))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.scale
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹)
                                    (nat_lit 3) (↑q : ℝ)
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ *
                                      (↑q : ℝ))
                                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (2 : ℕ))⁻¹ *
                                        (↑q : ℝ))))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((3 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false
                                    (nat_lit 3) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (3 : ℝ) (↑q : ℝ) false (nat_lit 3)
                                      (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))))))))
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (Params.B p ^ (2 : ℕ))⁻¹
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p81)) _p91
                                ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (2 : ℕ))).2.1
                                  ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (2 : ℕ) (Eq.refl true)).2.1
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        ((10 : ℝ) ^ (4 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p62))
                                        (Transcendence.Arith.Scl.Pack.atomM _p63) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p62))
                                              (Transcendence.Arith.Scl.Pack.atomP _p64)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                            ((10 : ℝ) ^ (4 : ℕ))
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p64))
                                            (Transcendence.Arith.Scl.Pack.atomP _p63)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                              false (nat_lit 10000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                        (Eq.refl true))
                                      (Params.B_ge p))))))
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (Params.B p ^ (2 : ℕ))⁻¹)
                              (Params.B p)⁻¹
                              (Transcendence.Arith.Scl.Pack.scaleM (Params.B p ^ (2 : ℕ))⁻¹ (nat_lit 128)
                                (Transcendence.Arith.Scl.Pack.atomM _p88))
                              (Transcendence.Arith.Scl.Pack.atomP _p84)
                              (Transcendence.Arith.Scl.RealTerm.notLe (Params.B p)⁻¹
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (Params.B p ^ (2 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.revLe
                                  (Transcendence.Arith.Scl.RealTerm.le (Params.B p)⁻¹
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (Params.B p ^ (2 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.add
                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))⁻¹)
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7)
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                  (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 7)
                                    (Params.B p)⁻¹ (Params.B p ^ (2 : ℕ))⁻¹
                                    ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).2.1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) ^ (4 : ℕ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p62))
                                          (Transcendence.Arith.Scl.Pack.atomM _p63) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p62))
                                                (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                              ((10 : ℝ) ^ (4 : ℕ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p64))
                                              (Transcendence.Arith.Scl.Pack.atomP _p63)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                false (nat_lit 10000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                          (Eq.refl true))
                                        (Params.B_ge p))))
                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                    (Transcendence.Arith.Scl.RealTerm.add
                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))⁻¹)
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7)
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p105)
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 7) _p111))
                                    (Transcendence.Arith.Scl.Pack.atomM _p113) (nat_lit 3199)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 49)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 594) _p114)
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                (Transcendence.Arith.Scl.Pack.atomP _p106))
                                              (Transcendence.Arith.Scl.Rules.Scale.enclose false (nat_lit 5)
                                                  (nat_lit 256) (nat_lit 594) (nat_lit 595) (Eq.refl true)
                                                  (Eq.refl true)).1))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 13868)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p102))
                                              (Transcendence.Arith.Scl.Pack.atomP _p115)
                                              Transcendence.Arith.Scl.Rules.one_rule)))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 200)
                                            (Transcendence.Arith.Scl.Pack.ofLT
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                                (Transcendence.Arith.Scl.Pack.atomM _p115))
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) _p111)
                                              Transcendence.Arith.Scl.Rules.log_two_false.1))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                                                (Transcendence.Arith.Scl.Pack.negM
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p116)
                                                (Transcendence.Arith.Scl.Pack.atomP _p113)
                                                (Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).1))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))⁻¹)
                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ))))
                                                (Transcendence.Arith.Scl.Pack.atomM _p105)
                                                (Transcendence.Arith.Scl.Pack.atomM _p104)
                                                (Transcendence.Arith.Scl.Rules.inv_rules false
                                                    (Params.B p ^ (2 : ℕ))).1)))))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                                              (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (2 : ℕ)))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p)) (nat_lit 2)
                                                (Transcendence.Arith.Scl.Pack.atomM _p112))
                                              (Transcendence.Arith.Scl.Pack.atomP _p104)
                                              (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (2 : ℕ)
                                                      (Eq.refl true)).2.2.1))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000)
                                                  (nat_lit 1))
                                                (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ)))
                                                (Transcendence.Arith.Scl.Pack.atomM _p103)
                                                (Transcendence.Arith.Scl.Pack.atomP _p107)
                                                (Transcendence.Arith.Scl.Rules.Scale.liftUnit false ((10 : ℝ) ^ (4 : ℕ))
                                                  false (nat_lit 10000) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                    (nat_lit 1)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.add
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625)
                                                    (nat_lit 1)))
                                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000)
                                                  (nat_lit 1))
                                                (Transcendence.Arith.Scl.Pack.addM
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625)
                                                    (nat_lit 1))
                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                      (nat_lit 1))
                                                    (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p109))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p108))
                                                (Transcendence.Arith.Scl.Pack.atomP _p103)
                                                (Transcendence.Arith.Scl.Rules.Scale.Kproduct false (nat_lit 10000)
                                                  (nat_lit 4) (nat_lit 2) (nat_lit 625) (Eq.refl true)
                                                  (Eq.refl true))))))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 12799)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                              (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1))
                                              _p114 (Transcendence.Arith.Scl.Pack.atomP _p109)
                                              (Transcendence.Arith.Scl.Rules.Scale.K2 false)))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1))
                                                  (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p106))
                                                (Transcendence.Arith.Scl.Pack.atomP _p108)
                                                (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 625)
                                                  (nat_lit 4) (nat_lit 5) (Eq.refl true))))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ)))
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p))
                                                (Transcendence.Arith.Scl.Pack.atomM _p107) _p116
                                                (Transcendence.Arith.Scl.liftLe false ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                                  (Params.B_ge p)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p62))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p63) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p62))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                        ((10 : ℝ) ^ (4 : ℕ))
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p64))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p63)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                          (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                            (nat_lit 10) (nat_lit 1)
                                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                    (Eq.refl true)))))))))
                                    (Eq.refl true))))))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 25599)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (1 : ℝ)))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))) (nat_lit 4)
                    (Transcendence.Arith.Scl.Pack.atomM _p27))
                  (Transcendence.Arith.Scl.Pack.addP _p73 (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 8) _p55))
                  ((Transcendence.Arith.Scl.Rules.weak_growth false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))).1
                    (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p66))
                          (Transcendence.Arith.Scl.Pack.atomM _p67) (nat_lit 99)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p66))
                                (Transcendence.Arith.Scl.Pack.atomP _p68)
                                (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  Transcendence.Arith.Scl.Rules.one_rule)))
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                (Transcendence.Arith.Scl.Pack.atomM _p68))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                (Transcendence.Arith.Scl.Pack.atomP _p67))
                              Transcendence.Arith.Scl.Rules.log_two_false.1))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                          (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                            (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                  (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                  (Transcendence.Arith.Scl.Pack.atomM _p49))
                                (Transcendence.Arith.Scl.Pack.atomP _p48)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                  (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                            (Eq.refl true)))))))))))))
    (Eq.refl true)
)

private lemma strip_cost :
    Real.log q * (16 / p.W + 16 * p.c ^ 2) + (p.B ^ 110)⁻¹ ≤
      p.c * p.sigma * (p.B⁻¹ / 4) := by
  exact (
Classical.byContradiction
  fun
    (h :
      ¬Real.log (↑q : ℝ) * ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) +
            (Params.B p ^ (110 : ℕ))⁻¹ ≤
          (Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * ((Params.B p)⁻¹ / (4 : ℝ))) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 134581148));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
      _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1)) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (5000 : ℕ))⁻¹) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (5000 : ℕ))) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false
        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
      _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false
        (Real.log (↑q : ℝ) * ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
      _p14;
  let _p16 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))) _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1)) _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false
        ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
      _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ))) _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.full _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.atomP _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p39 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.full _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.atomP _p42;
  let _p46 := Transcendence.Arith.Scl.Pack.atomM _p42;
  let _p47 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 68));
  let _p48 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹) _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.full _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 676));
  let _p52 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.full _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.full _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
  let _p59 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Real.log (↑q : ℝ) * ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p60 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)) _p59;
  let _p61 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))) _p60;
  let _p62 := Transcendence.Arith.Scl.Pack.full _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.tail _p63;
  let _p65 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 68));
  let _p66 := Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) _p65;
  let _p67 := Transcendence.Arith.Scl.Pack.full _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.tail _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.atomM _p68;
  let _p70 := Transcendence.Arith.Scl.Pack.atomP _p67;
  let _p71 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p72 := Transcendence.Arith.Scl.Pack.Slots.cons ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) _p71;
  let _p73 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) _p72;
  let _p74 := Transcendence.Arith.Scl.Pack.full _p73;
  let _p75 := Transcendence.Arith.Scl.Pack.tail _p74;
  let _p76 := Transcendence.Arith.Scl.Pack.tail _p75;
  let _p77 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4));
  let _p78 := Transcendence.Arith.Scl.Pack.full _p77;
  let _p79 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 68));
  let _p80 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (5000 : ℕ))⁻¹ _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.full _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.tail _p81;
  let _p83 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 3664));
  let _p84 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Real.log (↑q : ℝ) * ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))) _p83;
  let _p85 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)) _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (110 : ℕ))⁻¹ _p85;
  let _p87 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))) _p86;
  let _p88 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) _p87;
  let _p89 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * ((Params.B p)⁻¹ / (4 : ℝ))) _p88;
  let _p90 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Real.log (↑q : ℝ) * ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) +
        (Params.B p ^ (110 : ℕ))⁻¹)
      _p89;
  let _p91 := Transcendence.Arith.Scl.Pack.full _p90;
  let _p92 := Transcendence.Arith.Scl.Pack.tail _p91;
  let _p93 := Transcendence.Arith.Scl.Pack.tail _p92;
  let _p94 := Transcendence.Arith.Scl.Pack.tail _p93;
  let _p95 := Transcendence.Arith.Scl.Pack.tail _p94;
  let _p96 := Transcendence.Arith.Scl.Pack.tail _p95;
  let _p97 := Transcendence.Arith.Scl.Pack.tail _p96;
  let _p98 := Transcendence.Arith.Scl.Pack.atomP _p97;
  let _p99 := Transcendence.Arith.Scl.Pack.tail _p97;
  let _p100 := Transcendence.Arith.Scl.Pack.atomP _p93;
  let _p101 := Transcendence.Arith.Scl.Pack.atomP _p99;
  let _p102 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 895423771068));
  let _p103 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))) _p102;
  let _p104 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p103;
  let _p105 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))) _p104;
  let _p106 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p105;
  let _p107 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
      _p106;
  let _p108 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 100) (nat_lit 1))
      _p107;
  let _p109 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
      _p108;
  let _p110 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 25) (nat_lit 1))
      _p109;
  let _p111 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) _p110;
  let _p112 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p111;
  let _p113 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹)) _p112;
  let _p114 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))) _p113;
  let _p115 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹) _p114;
  let _p116 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹))
      _p115;
  let _p117 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))⁻¹) _p116;
  let _p118 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹) _p117;
  let _p119 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) _p118;
  let _p120 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false
        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
      _p119;
  let _p121 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))) _p120;
  let _p122 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ))) _p121;
  let _p123 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((100 : ℝ) * (↑q : ℝ))) _p122;
  let _p124 := Transcendence.Arith.Scl.Pack.full _p123;
  let _p125 := Transcendence.Arith.Scl.Pack.tail _p124;
  let _p126 := Transcendence.Arith.Scl.Pack.tail _p125;
  let _p127 := Transcendence.Arith.Scl.Pack.tail _p126;
  let _p128 := Transcendence.Arith.Scl.Pack.tail _p127;
  let _p129 := Transcendence.Arith.Scl.Pack.tail _p128;
  let _p130 := Transcendence.Arith.Scl.Pack.tail _p129;
  let _p131 := Transcendence.Arith.Scl.Pack.tail _p130;
  let _p132 := Transcendence.Arith.Scl.Pack.tail _p131;
  let _p133 := Transcendence.Arith.Scl.Pack.tail _p132;
  let _p134 := Transcendence.Arith.Scl.Pack.tail _p133;
  let _p135 := Transcendence.Arith.Scl.Pack.tail _p134;
  let _p136 := Transcendence.Arith.Scl.Pack.tail _p135;
  let _p137 := Transcendence.Arith.Scl.Pack.tail _p136;
  let _p138 := Transcendence.Arith.Scl.Pack.tail _p137;
  let _p139 := Transcendence.Arith.Scl.Pack.tail _p138;
  let _p140 := Transcendence.Arith.Scl.Pack.tail _p139;
  let _p141 := Transcendence.Arith.Scl.Pack.tail _p140;
  let _p142 := Transcendence.Arith.Scl.Pack.tail _p141;
  let _p143 := Transcendence.Arith.Scl.Pack.tail _p142;
  let _p144 := Transcendence.Arith.Scl.Pack.atomP _p143;
  let _p145 := Transcendence.Arith.Scl.Pack.atomP _p141;
  let _p146 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p147 := Transcendence.Arith.Scl.Pack.Slots.cons ((100 : ℝ) * (↑q : ℝ)) _p146;
  let _p148 := Transcendence.Arith.Scl.Pack.full _p147;
  let _p149 := Transcendence.Arith.Scl.Pack.tail _p148;
  let _p150 := Transcendence.Arith.Scl.Pack.tail _p143;
  let _p151 := Transcendence.Arith.Scl.Pack.tail _p150;
  let _p152 := Transcendence.Arith.Scl.Pack.atomP _p151;
  let _p153 := Transcendence.Arith.Scl.Pack.atomM _p132;
  let _p154 := Transcendence.Arith.Scl.Pack.atomM _p143;
  let _p155 := Transcendence.Arith.Scl.Pack.atomM _p135;
  let _p156 := Transcendence.Arith.Scl.Pack.atomM _p136;
  let _p157 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 800068));
  let _p158 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (110 : ℕ))) _p157;
  let _p159 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))) _p158;
  let _p160 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p159;
  let _p161 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))) _p160;
  let _p162 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p161;
  let _p163 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
      _p162;
  let _p164 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
      _p163;
  let _p165 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) _p164;
  let _p166 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p165;
  let _p167 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹)) _p166;
  let _p168 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹) _p167;
  let _p169 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹))
      _p168;
  let _p170 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))⁻¹) _p169;
  let _p171 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹) _p170;
  let _p172 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ))) _p171;
  let _p173 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (110 : ℕ))⁻¹) _p172;
  let _p174 := Transcendence.Arith.Scl.Pack.full _p173;
  let _p175 := Transcendence.Arith.Scl.Pack.tail _p174;
  let _p176 := Transcendence.Arith.Scl.Pack.tail _p175;
  let _p177 := Transcendence.Arith.Scl.Pack.tail _p176;
  let _p178 := Transcendence.Arith.Scl.Pack.tail _p177;
  let _p179 := Transcendence.Arith.Scl.Pack.tail _p178;
  let _p180 := Transcendence.Arith.Scl.Pack.tail _p179;
  let _p181 := Transcendence.Arith.Scl.Pack.tail _p180;
  let _p182 := Transcendence.Arith.Scl.Pack.tail _p181;
  let _p183 := Transcendence.Arith.Scl.Pack.tail _p182;
  let _p184 := Transcendence.Arith.Scl.Pack.tail _p183;
  let _p185 := Transcendence.Arith.Scl.Pack.tail _p184;
  let _p186 := Transcendence.Arith.Scl.Pack.tail _p185;
  let _p187 := Transcendence.Arith.Scl.Pack.tail _p186;
  let _p188 := Transcendence.Arith.Scl.Pack.atomP _p187;
  let _p189 := Transcendence.Arith.Scl.Pack.atomM _p187;
  let _p190 := Transcendence.Arith.Scl.Pack.tail _p187;
  let _p191 := Transcendence.Arith.Scl.Pack.tail _p190;
  let _p192 := Transcendence.Arith.Scl.Pack.tail _p191;
  let _p193 := Transcendence.Arith.Scl.Pack.atomP _p185;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 975999)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L false (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p20) _p37
                (Transcendence.Arith.Scl.liftLe false ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                    (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                          (Transcendence.Arith.Scl.Pack.atomP _p41) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p41))
                        (Transcendence.Arith.Scl.Pack.atomP _p40)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 8943986)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                (Transcendence.Arith.Scl.Pack.atomP _p44) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 129622)
              (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69) (Transcendence.Arith.Scl.Pack.atomM _p44))
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) _p45) Transcendence.Arith.Scl.Rules.log_two_false.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 399)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))))
                (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomP _p43))
                (Transcendence.Arith.Scl.Pack.atomP _p28)
                (Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (60 : ℕ))).1))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 399)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p43) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 60) _p37)
                (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (60 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3903999)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p46
                (Transcendence.Arith.Scl.Pack.atomP _p33) (Transcendence.Arith.Scl.Rules.Scale.K2 false))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 199)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (5000 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (5000 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p31) (Transcendence.Arith.Scl.Pack.atomM _p30)
                (Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (5000 : ℕ))).1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 199)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹)
                    (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p28))
                  (Transcendence.Arith.Scl.Pack.atomP _p29)
                  (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p ^ (60 : ℕ))⁻¹ (2 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 199)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000)
                    (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                  (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (5000 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (Params.B p))
                    (nat_lit 5000) (Transcendence.Arith.Scl.Pack.atomM _p36))
                  (Transcendence.Arith.Scl.Pack.atomP _p30)
                  (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (5000 : ℕ) (Eq.refl true)).2.2.1))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 975999)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p35)
                (Transcendence.Arith.Scl.Pack.atomP _p20)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit false ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 975999)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) (nat_lit 4)
                    (Transcendence.Arith.Scl.Pack.atomM _p33))
                  (Transcendence.Arith.Scl.Pack.atomM _p34))
                (Transcendence.Arith.Scl.Pack.atomP _p35)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct false (nat_lit 10000) (nat_lit 4) (nat_lit 2)
                  (nat_lit 625) (Eq.refl true) (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 975999)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p32))
                (Transcendence.Arith.Scl.Pack.atomP _p34)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 625) (nat_lit 4) (nat_lit 5)
                  (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15249)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 594)
                    _p46)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p32))
                  (Transcendence.Arith.Scl.Rules.Scale.enclose false (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 199)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L false ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (5000 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p26)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p31)
                    (Transcendence.Arith.Scl.Pack.atomP _p22))
                  ((Transcendence.Arith.Scl.Rules.Scale.lift false ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                        (Params.B p ^ (5000 : ℕ))⁻¹ false (nat_lit 16) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (Params.B p ^ (5000 : ℕ))⁻¹ false
                          (nat_lit 16) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))
                        (Eq.refl true)).1
                    ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (5000 : ℕ))).2.1
                      ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (5000 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (Params.B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                            (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                                  (Transcendence.Arith.Scl.Pack.atomP _p41) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p41))
                                (Transcendence.Arith.Scl.Pack.atomP _p40)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Params.B_ge p))))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 199)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L false
                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L false ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                (Transcendence.Arith.Scl.Pack.atomM _p27)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p23)
                  (Transcendence.Arith.Scl.Pack.atomP _p26))
                ((Transcendence.Arith.Scl.Rules.mul_rules false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                          ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)).2.2.2.2.2.2.2.2.2.2.1
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                    (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                          (Transcendence.Arith.Scl.Pack.atomP _p49)
                          ((Transcendence.Arith.Scl.Rules.mul_rules false
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (Params.B p ^ (5000 : ℕ))⁻¹).1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 99)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                      (Transcendence.Arith.Scl.Pack.atomP _p54)
                                      (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                        (1 : ℝ) Transcendence.Arith.Scl.Rules.one_rule)))
                                  (Transcendence.Arith.Scl.Pack.ofLT
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                      (Transcendence.Arith.Scl.Pack.atomM _p54))
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                      (Transcendence.Arith.Scl.Pack.atomP _p53))
                                    Transcendence.Arith.Scl.Rules.log_two_false.1))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56))
                                  (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                                        (Transcendence.Arith.Scl.Pack.atomP _p58)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                        (Transcendence.Arith.Scl.Pack.atomM _p58))
                                      (Transcendence.Arith.Scl.Pack.atomP _p57)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                        (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                  (Eq.refl true))))
                            ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (5000 : ℕ))).2.1
                              ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (5000 : ℕ) (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                                    (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                                          (Transcendence.Arith.Scl.Pack.atomP _p41)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                        ((10 : ℝ) ^ (4 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p41))
                                        (Transcendence.Arith.Scl.Pack.atomP _p40)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                          (nat_lit 10000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (Params.B_ge p)))))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹) (nat_lit 16)
                          (Transcendence.Arith.Scl.Pack.atomM _p49))
                        (Transcendence.Arith.Scl.Pack.atomP _p50)
                        (Transcendence.Arith.Scl.Monomial.Proof.dist (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                          ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (Params.B p ^ (5000 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                          (Transcendence.Arith.Scl.Monomial.Proof.scale (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                            (nat_lit 16) (Params.B p ^ (5000 : ℕ))⁻¹
                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                            (Params.B p ^ (5000 : ℕ))⁻¹ false (nat_lit 16) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (Params.B p ^ (5000 : ℕ))⁻¹ false
                              (nat_lit 16) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 199)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.L false ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.atomM _p29) (Transcendence.Arith.Scl.Pack.atomM _p22))
                (Transcendence.Arith.Scl.Pack.atomP _p25)
                ((Transcendence.Arith.Scl.Rules.Scale.lift false ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                      ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) false (nat_lit 16) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) false
                        (nat_lit 16) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))
                      (Eq.refl true)).1
                  ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p ^ (60 : ℕ))⁻¹ (2 : ℕ) (Eq.refl true)).2.1
                    ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (60 : ℕ))).2.1
                      ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (60 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (Params.B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                            (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                                  (Transcendence.Arith.Scl.Pack.atomP _p41) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p41))
                                (Transcendence.Arith.Scl.Pack.atomP _p40)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Params.B_ge p)))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 199)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L false
                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                (Transcendence.Arith.Scl.Rules.L false
                  (Real.log (↑q : ℝ) *
                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L false
                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomM _p21))
                (Transcendence.Arith.Scl.Pack.atomP _p24)
                ((Transcendence.Arith.Scl.Rules.mul_rules false (Real.log (↑q : ℝ))
                                          ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                            (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))).2.2.2.2.2.2.2.2.2.2.1
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    (Real.log (↑q : ℝ) *
                      ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p61))
                    (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p61))
                        (Transcendence.Arith.Scl.Pack.atomP _p63)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                          (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                                (Transcendence.Arith.Scl.Pack.atomP _p49)
                                ((Transcendence.Arith.Scl.Rules.mul_rules false
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (Params.B p ^ (5000 : ℕ))⁻¹).1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                      (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 99)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                          (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p52))
                                            (Transcendence.Arith.Scl.Pack.atomP _p54)
                                            (Transcendence.Arith.Scl.RealTerm.weaken
                                              Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                              Transcendence.Arith.Scl.Rules.one_rule)))
                                        (Transcendence.Arith.Scl.Pack.ofLT
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                            (Transcendence.Arith.Scl.Pack.atomM _p54))
                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                            (Transcendence.Arith.Scl.Pack.atomP _p53))
                                          Transcendence.Arith.Scl.Rules.log_two_false.1))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (2 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56))
                                        (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p56))
                                              (Transcendence.Arith.Scl.Pack.atomP _p58)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                              (Transcendence.Arith.Scl.Pack.atomM _p58))
                                            (Transcendence.Arith.Scl.Pack.atomP _p57)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false
                                              (nat_lit 2) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                        (Eq.refl true))))
                                  ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (5000 : ℕ))).2.1
                                    ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (5000 : ℕ)
                                            (Eq.refl true)).2.1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) ^ (4 : ℕ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                                          (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                              ((10 : ℝ) ^ (4 : ℕ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p41))
                                              (Transcendence.Arith.Scl.Pack.atomP _p40)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                false (nat_lit 10000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                          (Eq.refl true))
                                        (Params.B_ge p)))))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.Pack.scaleM
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomM _p49))
                              (Transcendence.Arith.Scl.Pack.atomP _p50)
                              (Transcendence.Arith.Scl.Monomial.Proof.dist
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (Params.B p ^ (5000 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                                (Transcendence.Arith.Scl.Monomial.Proof.scale
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (nat_lit 16)
                                  (Params.B p ^ (5000 : ℕ))⁻¹
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                  (Params.B p ^ (5000 : ℕ))⁻¹ false (nat_lit 16) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (Params.B p ^ (5000 : ℕ))⁻¹ false
                                    (nat_lit 16) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                          (Eq.refl true)))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                            ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p61))
                          (Transcendence.Arith.Scl.Pack.atomP _p62)
                          ((Transcendence.Arith.Scl.Rules.mul_rules false
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                        ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))).2.2.2.2.1
                            (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                  (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 99)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                        (Transcendence.Arith.Scl.Pack.atomP _p54)
                                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                          (1 : ℝ) Transcendence.Arith.Scl.Rules.one_rule)))
                                    (Transcendence.Arith.Scl.Pack.ofLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                        (Transcendence.Arith.Scl.Pack.atomM _p54))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                        (Transcendence.Arith.Scl.Pack.atomP _p53))
                                      Transcendence.Arith.Scl.Rules.log_two_false.1))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56))
                                    (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                                          (Transcendence.Arith.Scl.Pack.atomP _p58)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                          (Transcendence.Arith.Scl.Pack.atomM _p58))
                                        (Transcendence.Arith.Scl.Pack.atomP _p57)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                          (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                    (Eq.refl true)))))
                            (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                              ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p66)) _p69
                              (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                  (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                    ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p66)) _p70
                                    (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p ^ (60 : ℕ))⁻¹ (2 : ℕ)
                                        (Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                    ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.scaleM ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                    (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomM _p67))
                                  (Transcendence.Arith.Scl.Pack.atomP _p68)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                    ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) false (nat_lit 16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ)
                                      ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) false (nat_lit 16) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))
                              (Eq.refl true))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.add
                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                              ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                          (Real.log (↑q : ℝ) *
                            ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                          (Transcendence.Arith.Scl.Pack.addM
                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                              ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                            (Transcendence.Arith.Scl.Pack.atomM _p63) (Transcendence.Arith.Scl.Pack.atomM _p62))
                          (Transcendence.Arith.Scl.Pack.atomP _p64)
                          (Transcendence.Arith.Scl.Monomial.Proof.dist (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                            ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                            (Transcendence.Arith.Scl.RealTerm.add ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                              ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                            (Real.log (↑q : ℝ) *
                              ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                            (Transcendence.Arith.Scl.RealTerm.add
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                            (Transcendence.Arith.Scl.Monomial.Proof.join
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                              (Real.log (↑q : ℝ) *
                                ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                (((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                  (1 : ℝ)))
                              (Transcendence.Arith.Scl.Monomial.Proof.merge
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (1 : ℝ))
                                (((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                  (1 : ℝ))
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                    (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                  ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (1 : ℝ)
                                  (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                    (1 : ℝ))
                                  (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                    (1 : ℝ))
                                  (Transcendence.Arith.Scl.Monomial.Proof.left
                                    (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                      (1 : ℝ)))))
                              (Transcendence.Arith.Scl.Monomial.Proof.merge
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (1 : ℝ))
                                (((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                  (1 : ℝ))
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                    (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                  ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (1 : ℝ)
                                  (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                    (1 : ℝ))
                                  (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                    (1 : ℝ))
                                  (Transcendence.Arith.Scl.Monomial.Proof.left
                                    (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                      (1 : ℝ))))))
                            (Transcendence.Arith.Scl.Monomial.Proof.add (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                              ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹) ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                              (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                              (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))))
                            (Transcendence.Arith.Scl.Rules.add_rule ((16 : ℝ) / Params.B p ^ (5000 : ℕ))
                              ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 199)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L false ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L false
                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p25) (Transcendence.Arith.Scl.Pack.atomP _p21)
                  (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 0)
                    ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p66)) _p69 (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                            ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p66)) _p70
                            ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p ^ (60 : ℕ))⁻¹ (2 : ℕ)
                                    (Eq.refl true)).2.1
                              ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (60 : ℕ))).2.1
                                ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (60 : ℕ) (Eq.refl true)).2.1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      ((10 : ℝ) ^ (4 : ℕ))
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                                      (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p39))
                                            (Transcendence.Arith.Scl.Pack.atomP _p41)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                          ((10 : ℝ) ^ (4 : ℕ))
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p41))
                                          (Transcendence.Arith.Scl.Pack.atomP _p40)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                            (nat_lit 10000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                              (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                      (Eq.refl true))
                                    (Params.B_ge p)))))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                          ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                          (Transcendence.Arith.Scl.Pack.scaleM ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) (nat_lit 16)
                            (Transcendence.Arith.Scl.Pack.atomM _p67))
                          (Transcendence.Arith.Scl.Pack.atomP _p68)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                            ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) false (nat_lit 16) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                              false (nat_lit 16) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.Pack.concludeLE ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                      ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                      (Transcendence.Arith.Scl.Pack.atomP _p75) (Transcendence.Arith.Scl.Pack.atomM _p74) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.add ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                            ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                          ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                          (Transcendence.Arith.Scl.Pack.addM ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                            ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) (Transcendence.Arith.Scl.Pack.atomM _p76)
                            (Transcendence.Arith.Scl.Pack.atomM _p75))
                          (Transcendence.Arith.Scl.Pack.atomP _p74)
                          (Transcendence.Arith.Scl.Rules.add_rule ((16 : ℝ) / Params.B p ^ (5000 : ℕ))
                            ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.RealTerm.neg ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                          Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Pack.negM ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.Pack.atomP _p76))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p73))
                          (Transcendence.Arith.Scl.Pack.concludeLE
                            (Transcendence.Arith.Scl.RealTerm.neg ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                            Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p78)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77)) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                              ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                              (Transcendence.Arith.Scl.Pack.atomP _p78)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p80))
                                (Transcendence.Arith.Scl.Pack.atomM _p82) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      (Params.B p ^ (5000 : ℕ))⁻¹
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p80))
                                      (Transcendence.Arith.Scl.Pack.atomP _p81)
                                      ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (5000 : ℕ))).2.1
                                        ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (5000 : ℕ)
                                                (Eq.refl true)).2.1
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p39))
                                              (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                    (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                      (nat_lit 10) (nat_lit 1)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                              (Eq.refl true))
                                            (Params.B_ge p))))))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (Params.B p ^ (5000 : ℕ))⁻¹)
                                    ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                    (Transcendence.Arith.Scl.Pack.scaleM (Params.B p ^ (5000 : ℕ))⁻¹ (nat_lit 16)
                                      (Transcendence.Arith.Scl.Pack.atomM _p81))
                                    (Transcendence.Arith.Scl.Pack.atomP _p82)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                      (Params.B p ^ (5000 : ℕ))⁻¹ false (nat_lit 16) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (Params.B p ^ (5000 : ℕ))⁻¹
                                        false (nat_lit 16) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))
                                (Eq.refl true)))
                            (Eq.refl true))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 199)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L false
                    (Real.log (↑q : ℝ) *
                      ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L false
                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p24)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p27)
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p45))
                  (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 1)
                    (Real.log (↑q : ℝ) *
                      ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      (Real.log (↑q : ℝ) *
                        ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p61))
                      (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p61))
                          (Transcendence.Arith.Scl.Pack.atomP _p63)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                            (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                                  (Transcendence.Arith.Scl.Pack.atomP _p49)
                                  ((Transcendence.Arith.Scl.Rules.mul_rules false
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (Params.B p ^ (5000 : ℕ))⁻¹).1
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                        (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 99)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p52))
                                              (Transcendence.Arith.Scl.Pack.atomP _p54)
                                              (Transcendence.Arith.Scl.RealTerm.weaken
                                                Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                Transcendence.Arith.Scl.Rules.one_rule)))
                                          (Transcendence.Arith.Scl.Pack.ofLT
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                              (Transcendence.Arith.Scl.Pack.atomM _p54))
                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                              (Transcendence.Arith.Scl.Pack.atomP _p53))
                                            Transcendence.Arith.Scl.Rules.log_two_false.1))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                                        (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          (2 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56))
                                          (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                (Transcendence.Arith.Scl.Pack.atomP _p58)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                                (Transcendence.Arith.Scl.Pack.atomM _p58))
                                              (Transcendence.Arith.Scl.Pack.atomP _p57)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false
                                                (nat_lit 2) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                          (Eq.refl true))))
                                    ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (5000 : ℕ))).2.1
                                      ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (5000 : ℕ)
                                              (Eq.refl true)).2.1
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            ((10 : ℝ) ^ (4 : ℕ))
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p39))
                                            (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                ((10 : ℝ) ^ (4 : ℕ))
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                  false (nat_lit 10000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                    (nat_lit 1)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                            (Eq.refl true))
                                          (Params.B_ge p)))))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.Pack.scaleM
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                  (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomM _p49))
                                (Transcendence.Arith.Scl.Pack.atomP _p50)
                                (Transcendence.Arith.Scl.Monomial.Proof.dist
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                  ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (Params.B p ^ (5000 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.scale
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (nat_lit 16)
                                    (Params.B p ^ (5000 : ℕ))⁻¹
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                    (Params.B p ^ (5000 : ℕ))⁻¹ false (nat_lit 16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (Params.B p ^ (5000 : ℕ))⁻¹ false
                                      (nat_lit 16) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                            (Eq.refl true)))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                              ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p61))
                            (Transcendence.Arith.Scl.Pack.atomP _p62)
                            ((Transcendence.Arith.Scl.Rules.mul_rules false
                                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                          ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))).2.2.2.2.1
                              (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                    (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 99)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                        (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                          (Transcendence.Arith.Scl.Pack.atomP _p54)
                                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ) Transcendence.Arith.Scl.Rules.one_rule)))
                                      (Transcendence.Arith.Scl.Pack.ofLT
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                          (Transcendence.Arith.Scl.Pack.atomM _p54))
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                          (Transcendence.Arith.Scl.Pack.atomP _p53))
                                        Transcendence.Arith.Scl.Rules.log_two_false.1))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                                    (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (2 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56))
                                      (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p56))
                                            (Transcendence.Arith.Scl.Pack.atomP _p58)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                            (Transcendence.Arith.Scl.Pack.atomM _p58))
                                          (Transcendence.Arith.Scl.Pack.atomP _p57)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                            (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                      (Eq.refl true)))))
                              (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p66)) _p69
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                      ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p66))
                                      _p70
                                      (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p ^ (60 : ℕ))⁻¹ (2 : ℕ)
                                          (Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                      ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                    ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.scaleM ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                      (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomM _p67))
                                    (Transcendence.Arith.Scl.Pack.atomP _p68)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                      ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                      ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) false (nat_lit 16) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ)
                                        ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) false (nat_lit 16) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))
                                (Eq.refl true))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.add
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                            (Real.log (↑q : ℝ) *
                              ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                            (Transcendence.Arith.Scl.Pack.addM
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                              (Transcendence.Arith.Scl.Pack.atomM _p63) (Transcendence.Arith.Scl.Pack.atomM _p62))
                            (Transcendence.Arith.Scl.Pack.atomP _p64)
                            (Transcendence.Arith.Scl.Monomial.Proof.dist
                              (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                              ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                              (Transcendence.Arith.Scl.RealTerm.add ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                              (Real.log (↑q : ℝ) *
                                ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                              (Transcendence.Arith.Scl.RealTerm.add
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                              (Transcendence.Arith.Scl.Monomial.Proof.join
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                (Real.log (↑q : ℝ) *
                                  ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                    (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.merge
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                  ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (1 : ℝ))
                                  (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                    (1 : ℝ))
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                      (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single
                                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (1 : ℝ)
                                    (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                      (1 : ℝ))
                                    (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                      (1 : ℝ))
                                    (Transcendence.Arith.Scl.Monomial.Proof.left
                                      (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                          (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                        (1 : ℝ)))))
                                (Transcendence.Arith.Scl.Monomial.Proof.merge
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                  ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (1 : ℝ))
                                  (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                    (1 : ℝ))
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                      (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single
                                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (1 : ℝ)
                                    (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                      (1 : ℝ))
                                    (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                      (1 : ℝ))
                                    (Transcendence.Arith.Scl.Monomial.Proof.left
                                      (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                          (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                        (1 : ℝ))))))
                              (Transcendence.Arith.Scl.Monomial.Proof.add
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                                (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))))
                              (Transcendence.Arith.Scl.Rules.add_rule ((16 : ℝ) / Params.B p ^ (5000 : ℕ))
                                ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.Pack.concludeLE
                      (Real.log (↑q : ℝ) *
                        ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                      _p98
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                        (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p96))
                      (nat_lit 15)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                              (Transcendence.Arith.Scl.Pack.ofLT
                                ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * ((Params.B p)⁻¹ / (4 : ℝ)))
                                (Real.log (↑q : ℝ) *
                                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) +
                                  (Params.B p ^ (110 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.Pack.atomM _p92) (Transcendence.Arith.Scl.Pack.atomP _p91)
                                (Transcendence.Arith.Scl.Asym.realNLe
                                  (Real.log (↑q : ℝ) *
                                      ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) +
                                    (Params.B p ^ (110 : ℕ))⁻¹)
                                  ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * ((Params.B p)⁻¹ / (4 : ℝ)))
                                  h)))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                              (Transcendence.Arith.Scl.Pack.ofEq
                                (Real.log (↑q : ℝ) *
                                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) +
                                  (Params.B p ^ (110 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.add
                                  (Real.log (↑q : ℝ) *
                                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  (Params.B p ^ (110 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.Pack.atomM _p91)
                                (Transcendence.Arith.Scl.Pack.addP _p98 (Transcendence.Arith.Scl.Pack.atomP _p95))
                                (Transcendence.Arith.Scl.Rules.add_rule
                                  (Real.log (↑q : ℝ) *
                                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  (Params.B p ^ (110 : ℕ))⁻¹))))
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                  ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * ((Params.B p)⁻¹ / (4 : ℝ))))
                                (Transcendence.Arith.Scl.Pack.atomM _p99)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                  (Transcendence.Arith.Scl.Pack.atomP _p92))
                                (Transcendence.Arith.Scl.Monomial.Proof.dist
                                  ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((Params.B p)⁻¹ * (4 : ℝ)⁻¹))
                                  (Params.B p)⁻¹
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                    ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ *
                                      ((Params.B p)⁻¹ / (4 : ℝ))))
                                  ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
                                  (Transcendence.Arith.Scl.Monomial.Proof.scale
                                    ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹) (nat_lit 4)
                                    ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                                    ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * ((Params.B p)⁻¹ / (4 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.join
                                      ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ *
                                        ((Params.B p)⁻¹ * (4 : ℝ)⁻¹))
                                      ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ *
                                        ((Params.B p)⁻¹ / (4 : ℝ)))
                                      ((Params.B p)⁻¹ * (4 : ℝ)⁻¹ *
                                        ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.merge
                                        ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹)
                                        ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                                        ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ)))
                                        ((Params.B p)⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                        ((Params.B p)⁻¹ * (4 : ℝ)⁻¹ *
                                          ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.merge (Params.B p ^ (60 : ℕ))⁻¹
                                          (Params.B p ^ (45 : ℕ))⁻¹ ((Params.B p ^ (60 : ℕ))⁻¹ * (1 : ℝ))
                                          ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))
                                          ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.single (Params.B p ^ (60 : ℕ))⁻¹)
                                          (Transcendence.Arith.Scl.Monomial.Proof.single (Params.B p ^ (45 : ℕ))⁻¹)
                                          (Transcendence.Arith.Scl.Monomial.Proof.takeL (Params.B p ^ (60 : ℕ))⁻¹
                                            (1 : ℝ) ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))
                                            ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))
                                            (Transcendence.Arith.Scl.Monomial.Proof.left
                                              ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ)))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single ((Params.B p)⁻¹ * (4 : ℝ)⁻¹))
                                        (Transcendence.Arith.Scl.Monomial.Proof.takeR ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                                          ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))) (1 : ℝ)
                                          ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.right
                                            ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.merge
                                        ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹)
                                        ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                                        ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ)))
                                        ((Params.B p)⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                        ((Params.B p)⁻¹ * (4 : ℝ)⁻¹ *
                                          ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.merge (Params.B p ^ (60 : ℕ))⁻¹
                                          (Params.B p ^ (45 : ℕ))⁻¹ ((Params.B p ^ (60 : ℕ))⁻¹ * (1 : ℝ))
                                          ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))
                                          ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.single (Params.B p ^ (60 : ℕ))⁻¹)
                                          (Transcendence.Arith.Scl.Monomial.Proof.single (Params.B p ^ (45 : ℕ))⁻¹)
                                          (Transcendence.Arith.Scl.Monomial.Proof.takeL (Params.B p ^ (60 : ℕ))⁻¹
                                            (1 : ℝ) ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))
                                            ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))
                                            (Transcendence.Arith.Scl.Monomial.Proof.left
                                              ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ)))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single ((Params.B p)⁻¹ * (4 : ℝ)⁻¹))
                                        (Transcendence.Arith.Scl.Monomial.Proof.takeR ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                                          ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))) (1 : ℝ)
                                          ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.right
                                            ((Params.B p ^ (60 : ℕ))⁻¹ * ((Params.B p ^ (45 : ℕ))⁻¹ * (1 : ℝ))))))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p)⁻¹ * (4 : ℝ)⁻¹)
                                    (Params.B p)⁻¹ false (nat_lit 1) (nat_lit 3)
                                    (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p)⁻¹ (4 : ℝ)⁻¹ false
                                      (nat_lit 1) (nat_lit 4)
                                      (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))))))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                              (Transcendence.Arith.Scl.Pack.ofEq
                                (Real.log (↑q : ℝ) *
                                  ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                (Transcendence.Arith.Scl.RealTerm.add
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                                (Transcendence.Arith.Scl.Pack.atomM _p97)
                                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p96)
                                  (Transcendence.Arith.Scl.Pack.atomP _p94))
                                (Transcendence.Arith.Scl.Monomial.Proof.dist
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                  ((16 : ℝ) / Params.B p ^ (5000 : ℕ) + (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                  (Transcendence.Arith.Scl.RealTerm.add ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                    ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  (Real.log (↑q : ℝ) *
                                    ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                      (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  (Transcendence.Arith.Scl.RealTerm.add
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.join
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                    (Real.log (↑q : ℝ) *
                                      ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                          (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                        (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.merge
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                      ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (1 : ℝ))
                                      (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                          (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                        (1 : ℝ))
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                        (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                            (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                          (1 : ℝ)))
                                      (Transcendence.Arith.Scl.Monomial.Proof.single
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                                      (Transcendence.Arith.Scl.Monomial.Proof.single
                                        ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                          (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                      (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (1 : ℝ)
                                        (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                            (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                          (1 : ℝ))
                                        (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                            (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                          (1 : ℝ))
                                        (Transcendence.Arith.Scl.Monomial.Proof.left
                                          (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                              (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                            (1 : ℝ)))))
                                    (Transcendence.Arith.Scl.Monomial.Proof.merge
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                      ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                        (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (1 : ℝ))
                                      (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                          (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                        (1 : ℝ))
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                        (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                            (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                          (1 : ℝ)))
                                      (Transcendence.Arith.Scl.Monomial.Proof.single
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                                      (Transcendence.Arith.Scl.Monomial.Proof.single
                                        ((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                          (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                      (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (1 : ℝ)
                                        (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                            (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                          (1 : ℝ))
                                        (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                            (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                          (1 : ℝ))
                                        (Transcendence.Arith.Scl.Monomial.Proof.left
                                          (((16 : ℝ) / Params.B p ^ (5000 : ℕ) +
                                              (16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) *
                                            (1 : ℝ))))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.add
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                    ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)
                                    ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹))
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                        ((16 : ℝ) * (Params.B p ^ (5000 : ℕ))⁻¹)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                        ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))))
                                  (Transcendence.Arith.Scl.Rules.add_rule ((16 : ℝ) / Params.B p ^ (5000 : ℕ))
                                    ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))))))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                              (Transcendence.Arith.Scl.Pack.ofEq
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                  ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                (Transcendence.Arith.Scl.Pack.atomM _p94)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) _p100)
                                (Transcendence.Arith.Scl.Monomial.Proof.dist
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                  ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                    ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.scale
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) (nat_lit 16)
                                    ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                        (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    ((16 : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                    ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) false (nat_lit 16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ)
                                      ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)) false (nat_lit 16) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p90)) _p100
                                ((Transcendence.Arith.Scl.Rules.mul_rules false
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                      ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))).1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                      (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 99)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                          (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p52))
                                            (Transcendence.Arith.Scl.Pack.atomP _p54)
                                            (Transcendence.Arith.Scl.RealTerm.weaken
                                              Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                              Transcendence.Arith.Scl.Rules.one_rule)))
                                        (Transcendence.Arith.Scl.Pack.ofLT
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                            (Transcendence.Arith.Scl.Pack.atomM _p54))
                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                            (Transcendence.Arith.Scl.Pack.atomP _p53))
                                          Transcendence.Arith.Scl.Rules.log_two_false.1))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (2 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56))
                                        (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p56))
                                              (Transcendence.Arith.Scl.Pack.atomP _p58)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                              (Transcendence.Arith.Scl.Pack.atomM _p58))
                                            (Transcendence.Arith.Scl.Pack.atomP _p57)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false
                                              (nat_lit 2) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                        (Eq.refl true))))
                                  ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p ^ (60 : ℕ))⁻¹ (2 : ℕ)
                                          (Eq.refl true)).2.1
                                    ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (60 : ℕ))).2.1
                                      ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (60 : ℕ)
                                              (Eq.refl true)).2.1
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            ((10 : ℝ) ^ (4 : ℕ))
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p39))
                                            (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                ((10 : ℝ) ^ (4 : ℕ))
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                  false (nat_lit 10000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                    (nat_lit 1)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                            (Eq.refl true))
                                          (Params.B_ge p)))))))))
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.ofLT
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                    (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
                                (Transcendence.Arith.Scl.Pack.scaleM
                                  (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                  (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomM _p93))
                                _p101
                                (Transcendence.Arith.Scl.RealTerm.notLe
                                  ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                      (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                  (Transcendence.Arith.Scl.revLe
                                    (Transcendence.Arith.Scl.RealTerm.le
                                      ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                          (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                                    (Transcendence.Arith.Scl.Rules.L false
                                      ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹))
                                    (Transcendence.Arith.Scl.RealTerm.add
                                      (Transcendence.Arith.Scl.Rules.L false
                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                          (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                    (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 8)
                                      ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                        (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))
                                      ((Transcendence.Arith.Scl.Rules.mul_rules false
                                            ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹) (Params.B p)⁻¹).1
                                        ((Transcendence.Arith.Scl.Rules.mul_rules false (Params.B p ^ (60 : ℕ))⁻¹
                                              (Params.B p ^ (45 : ℕ))⁻¹).1
                                          ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (60 : ℕ))).2.1
                                            ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (60 : ℕ)
                                                    (Eq.refl true)).2.1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                      ((10 : ℝ) ^ (4 : ℕ))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                        (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                          (nat_lit 10) (nat_lit 1)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                  (Eq.refl true))
                                                (Params.B_ge p))))
                                          ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (45 : ℕ))).2.1
                                            ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (45 : ℕ)
                                                    (Eq.refl true)).2.1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                      ((10 : ℝ) ^ (4 : ℕ))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                        (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                          (nat_lit 10) (nat_lit 1)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                  (Eq.refl true))
                                                (Params.B_ge p)))))
                                        ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).2.1
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p39))
                                              (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                    (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                      (nat_lit 10) (nat_lit 1)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                              (Eq.refl true))
                                            (Params.B_ge p)))))
                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                      (Transcendence.Arith.Scl.RealTerm.add
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                            (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                      (Transcendence.Arith.Scl.Rules.L false
                                        ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹))
                                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p127)
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 8) _p144))
                                      (Transcendence.Arith.Scl.Pack.atomM _p131) (nat_lit 419430399)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                  (Transcendence.Arith.Scl.Rules.L false ((100 : ℝ) * (↑q : ℝ)))
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p124) _p145
                                                  (Transcendence.Arith.Scl.liftLe false ((100 : ℝ) * (↑q : ℝ))
                                                    (Params.B p) (Params.q_bound p)
                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                      Transcendence.Arith.Scl.RealTerm.zero ((100 : ℝ) * (↑q : ℝ))
                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                        (Transcendence.Arith.Scl.Pack.envOf _p147))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p148) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                            Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                              (Transcendence.Arith.Scl.Pack.envOf _p147))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p149)
                                                            (Transcendence.Arith.Scl.chainSW
                                                              Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                                Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                                  (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                                        (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p58)
                                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                                      (1 : ℝ))
                                                                    (2 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                      (nat_lit 2)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p58))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p57)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ)
                                                                      (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                        (nat_lit 2)))))
                                                                (Eq.refl true))
                                                              (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q
                                                                (Params.q_ge p)))))
                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                            (↑q : ℝ))
                                                          ((100 : ℝ) * (↑q : ℝ))
                                                          (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ) (nat_lit 100)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p149))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p148)
                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                            ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                                                            (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ)
                                                              false (nat_lit 100) (nat_lit 1)
                                                              (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                (nat_lit 100))))))
                                                      (Eq.refl true)))))
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 44785438066)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p123))
                                                  _p152 Transcendence.Arith.Scl.Rules.one_rule)))
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 746323542)
                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p151))
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) _p144)
                                                  Transcendence.Arith.Scl.Rules.log_two_false.1))
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                                                  (Transcendence.Arith.Scl.Pack.ofEq
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹)
                                                    (Transcendence.Arith.Scl.RealTerm.neg
                                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))))
                                                    _p153 (Transcendence.Arith.Scl.Pack.atomM _p150)
                                                    (Transcendence.Arith.Scl.Rules.inv_rules false
                                                        (Params.B p ^ (60 : ℕ))).1))
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.neg
                                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))))
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))⁻¹)
                                                    (Transcendence.Arith.Scl.Pack.negM
                                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ)))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p142))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p130)
                                                    (Transcendence.Arith.Scl.Rules.inv_rules false
                                                        (Params.B p ^ (45 : ℕ))).1)))))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.neg
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                                                  (Transcendence.Arith.Scl.Pack.negM
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p145)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p129)
                                                  (Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).1))
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ)))
                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p)) (nat_lit 60)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p141))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p150)
                                                    (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (60 : ℕ)
                                                            (Eq.refl true)).2.2.1))
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                                                  (Transcendence.Arith.Scl.Pack.ofEq
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ)))
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45)
                                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p142)
                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 45) _p145)
                                                    (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (45 : ℕ)
                                                            (Eq.refl true)).2.2.1))))
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 23488089599)
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1))
                                                  _p154 (Transcendence.Arith.Scl.Pack.atomP _p135)
                                                  (Transcendence.Arith.Scl.Rules.Scale.K2 false)))
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                                                  (Transcendence.Arith.Scl.Pack.ofEq
                                                    (Transcendence.Arith.Scl.Rules.L false
                                                      ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p133)
                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2)
                                                      (Transcendence.Arith.Scl.Pack.atomP _p132))
                                                    (Transcendence.Arith.Scl.Rules.npowLit false
                                                            (Params.B p ^ (60 : ℕ))⁻¹ (2 : ℕ) (Eq.refl true)).2.2.1))
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 5872019199)
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000)
                                                      (nat_lit 1))
                                                    (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ)))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p140)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p125)
                                                    (Transcendence.Arith.Scl.Rules.Scale.liftUnit false
                                                      ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000) (nat_lit 1)
                                                      (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                        (nat_lit 10) (nat_lit 1)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))))))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 5872019199)
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                        (nat_lit 1)))
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000)
                                                    (nat_lit 1))
                                                  (Transcendence.Arith.Scl.Pack.addM
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                        (nat_lit 1)))
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625)
                                                      (nat_lit 1))
                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                        (nat_lit 1))
                                                      (nat_lit 4) _p155)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p138))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p140)
                                                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct false (nat_lit 10000)
                                                    (nat_lit 4) (nat_lit 2) (nat_lit 625) (Eq.refl true)
                                                    (Eq.refl true))))
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                        (nat_lit 1)))
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 25)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 100)
                                                    (nat_lit 1))
                                                  (Transcendence.Arith.Scl.Pack.addM
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                        (nat_lit 1)))
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 25)
                                                      (nat_lit 1))
                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                        (nat_lit 1))
                                                      (nat_lit 2) _p155)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p137))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p139)
                                                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct false (nat_lit 100)
                                                    (nat_lit 2) (nat_lit 2) (nat_lit 25) (Eq.refl true)
                                                    (Eq.refl true)))))
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 5872019199)
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625)
                                                    (nat_lit 1))
                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5)
                                                      (nat_lit 1))
                                                    (nat_lit 4) _p156)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p138)
                                                  (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 625)
                                                    (nat_lit 4) (nat_lit 5) (Eq.refl true))))
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5)
                                                        (nat_lit 1)))
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 25)
                                                      (nat_lit 1))
                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5)
                                                        (nat_lit 1))
                                                      (nat_lit 2) _p156)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p137)
                                                    (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 25)
                                                      (nat_lit 2) (nat_lit 5) (Eq.refl true))))
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 91750349)
                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5)
                                                        (nat_lit 1)))
                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 594)
                                                      _p154)
                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                      (Transcendence.Arith.Scl.Pack.atomP _p136))
                                                    (Transcendence.Arith.Scl.Rules.Scale.enclose false (nat_lit 5)
                                                        (nat_lit 256) (nat_lit 594) (nat_lit 595) (Eq.refl true)
                                                        (Eq.refl true)).1)))))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 5872019199)
                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                  (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ)))
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p125) _p145
                                                  (Transcendence.Arith.Scl.liftLe false ((10 : ℝ) ^ (4 : ℕ))
                                                    (Params.B p) (Params.B_ge p)
                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                      Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                        (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                            Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                              (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                            Transcendence.Arith.Scl.Rules.one_rule))
                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000)
                                                            (1 : ℝ))
                                                          ((10 : ℝ) ^ (4 : ℕ))
                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                            ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                            (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                              (nat_lit 10) (nat_lit 1)
                                                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                      (Eq.refl true)))))
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                                                      (Transcendence.Arith.Scl.Rules.L false
                                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))))
                                                    (Transcendence.Arith.Scl.RealTerm.add
                                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576)
                                                        (1 : ℝ)))
                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                      (Transcendence.Arith.Scl.Rules.L false
                                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                                                      (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p126))
                                                    (Transcendence.Arith.Scl.Pack.addP
                                                      (Transcendence.Arith.Scl.Pack.atomP _p128)
                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p152))
                                                    ((Transcendence.Arith.Scl.Rules.log_rules false
                                                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))).2.1
                                                      (Transcendence.Arith.Scl.RealTerm.weaken
                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                            Transcendence.Arith.Scl.RealTerm.zero
                                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                            (Transcendence.Arith.Scl.Pack.zeroP
                                                              (Transcendence.Arith.Scl.Pack.envOf _p52))
                                                            (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 99)
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                  Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p52))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p54)
                                                                  (Transcendence.Arith.Scl.RealTerm.weaken
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    Transcendence.Arith.Scl.Rules.one_rule)))
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69)
                                                                  (1 : ℝ))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                  (nat_lit 69)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p54))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p53))
                                                                Transcendence.Arith.Scl.Rules.log_two_false.1))
                                                            (Eq.refl true))
                                                          (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                                                            (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q
                                                              (Params.q_ge p))
                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                              Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p58)
                                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                                    (1 : ℝ))
                                                                  (2 : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 2)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p58))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p57)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ)
                                                                    (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                      (nat_lit 2)))))
                                                              (Eq.refl true))))))))
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.add
                                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 100)
                                                        (nat_lit 1)))
                                                    (Transcendence.Arith.Scl.Rules.L false ((100 : ℝ) * (↑q : ℝ)))
                                                    (Transcendence.Arith.Scl.Pack.addM
                                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 100)
                                                        (nat_lit 1))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p128)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p139))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p124)
                                                    ((Transcendence.Arith.Scl.Rules.Scale.lift false
                                                          ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                                                          (nat_lit 1)
                                                          (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ)
                                                            false (nat_lit 100) (nat_lit 1)
                                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))
                                                          (Eq.refl true)).1
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroP
                                                            (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                          (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                                  (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p58)
                                                                Transcendence.Arith.Scl.Rules.one_rule))
                                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                                (1 : ℝ))
                                                              (2 : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                                                (Transcendence.Arith.Scl.Pack.atomM _p58))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p57)
                                                              (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ)
                                                                (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                                          (Eq.refl true))
                                                        (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q
                                                          (Params.q_ge p))))))))
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹)
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))⁻¹))
                                                  (Transcendence.Arith.Scl.Rules.L false
                                                    ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹))
                                                  (Transcendence.Arith.Scl.Pack.addM
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹)
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))⁻¹)
                                                    _p153 (Transcendence.Arith.Scl.Pack.atomM _p130))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p134)
                                                  ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                                            (Params.B p ^ (60 : ℕ))⁻¹
                                                                            (Params.B p ^
                                                                                (45 : ℕ))⁻¹).2.2.2.2.2.2.2.2.2.2.1
                                                    ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                          (Params.B p ^ (60 : ℕ))⁻¹ (Params.B p ^ (45 : ℕ))⁻¹).1
                                                      ((Transcendence.Arith.Scl.Rules.inv_rules false
                                                              (Params.B p ^ (60 : ℕ))).2.1
                                                        ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p)
                                                                (60 : ℕ) (Eq.refl true)).2.1
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                            (Params.B p)
                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                              Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 10000) (1 : ℝ))
                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 10000)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                    ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                      (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                        (nat_lit 10))))))
                                                              (Eq.refl true))
                                                            (Params.B_ge p))))
                                                      ((Transcendence.Arith.Scl.Rules.inv_rules false
                                                              (Params.B p ^ (45 : ℕ))).2.1
                                                        ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p)
                                                                (45 : ℕ) (Eq.refl true)).2.1
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                            (Params.B p)
                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                              Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 10000) (1 : ℝ))
                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 10000)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                    ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                      (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                        (nat_lit 10))))))
                                                              (Eq.refl true))
                                                            (Params.B_ge p))))))))
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.add
                                                      (Transcendence.Arith.Scl.Rules.L false
                                                        ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹))
                                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹))
                                                    (Transcendence.Arith.Scl.Rules.L false
                                                      ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ *
                                                        (Params.B p)⁻¹))
                                                    (Transcendence.Arith.Scl.Pack.addM
                                                      (Transcendence.Arith.Scl.Rules.L false
                                                        ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹))
                                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p134)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p129))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p131)
                                                    ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                                              ((Params.B p ^ (60 : ℕ))⁻¹ *
                                                                                (Params.B p ^ (45 : ℕ))⁻¹)
                                                                              (Params.B p)⁻¹).2.2.2.2.2.2.2.2.2.2.1
                                                      ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                            ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹)
                                                            (Params.B p)⁻¹).1
                                                        ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                              (Params.B p ^ (60 : ℕ))⁻¹ (Params.B p ^ (45 : ℕ))⁻¹).1
                                                          ((Transcendence.Arith.Scl.Rules.inv_rules false
                                                                  (Params.B p ^ (60 : ℕ))).2.1
                                                            ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p)
                                                                    (60 : ℕ) (Eq.refl true)).2.1
                                                              (Transcendence.Arith.Scl.chainSW
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                                          (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 10000) (1 : ℝ))
                                                                      ((10 : ℝ) ^ (4 : ℕ))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 10000)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                        ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                                                        (nat_lit 10000) (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                          (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                            (nat_lit 10))))))
                                                                  (Eq.refl true))
                                                                (Params.B_ge p))))
                                                          ((Transcendence.Arith.Scl.Rules.inv_rules false
                                                                  (Params.B p ^ (45 : ℕ))).2.1
                                                            ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p)
                                                                    (45 : ℕ) (Eq.refl true)).2.1
                                                              (Transcendence.Arith.Scl.chainSW
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                                          (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 10000) (1 : ℝ))
                                                                      ((10 : ℝ) ^ (4 : ℕ))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 10000)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                        ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                                                        (nat_lit 10000) (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                          (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                            (nat_lit 10))))))
                                                                  (Eq.refl true))
                                                                (Params.B_ge p)))))
                                                        ((Transcendence.Arith.Scl.Rules.inv_rules false
                                                                (Params.B p)).2.1
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                            (Params.B p)
                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                              Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 10000) (1 : ℝ))
                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 10000)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                    ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                      (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                        (nat_lit 10))))))
                                                              (Eq.refl true))
                                                            (Params.B_ge p)))))))
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                                                  (Transcendence.Arith.Scl.Pack.ofEq
                                                    (Transcendence.Arith.Scl.Rules.L false
                                                      (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) *
                                                        (Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ)))
                                                    (Transcendence.Arith.Scl.RealTerm.add
                                                      (Transcendence.Arith.Scl.Rules.L false
                                                        (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                                                      (Transcendence.Arith.Scl.Rules.L false
                                                        ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p127)
                                                    (Transcendence.Arith.Scl.Pack.addP
                                                      (Transcendence.Arith.Scl.Pack.atomP _p126)
                                                      (Transcendence.Arith.Scl.Pack.atomP _p133))
                                                    ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                                              (Transcendence.Arith.Scl.Rules.L false
                                                                                (↑q : ℝ))
                                                                              ((Params.B p ^ (60 : ℕ))⁻¹ ^
                                                                                (2 : ℕ))).2.2.2.2.2.2.2.2.2.2.1
                                                      ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                            (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                                            ((Params.B p ^ (60 : ℕ))⁻¹ ^ (2 : ℕ))).1
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                          (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                            Transcendence.Arith.Scl.RealTerm.zero
                                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                            (Transcendence.Arith.Scl.Pack.zeroP
                                                              (Transcendence.Arith.Scl.Pack.envOf _p52))
                                                            (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 99)
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                  Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p52))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p54)
                                                                  (Transcendence.Arith.Scl.RealTerm.weaken
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    Transcendence.Arith.Scl.Rules.one_rule)))
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69)
                                                                  (1 : ℝ))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                  (nat_lit 69)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p54))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p53))
                                                                Transcendence.Arith.Scl.Rules.log_two_false.1))
                                                            (Eq.refl true))
                                                          (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                                                            (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q
                                                              (Params.q_ge p))
                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                              Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p58)
                                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                                    (1 : ℝ))
                                                                  (2 : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 2)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p58))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p57)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ)
                                                                    (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                      (nat_lit 2)))))
                                                              (Eq.refl true))))
                                                        ((Transcendence.Arith.Scl.Rules.npowLit false
                                                                (Params.B p ^ (60 : ℕ))⁻¹ (2 : ℕ) (Eq.refl true)).2.1
                                                          ((Transcendence.Arith.Scl.Rules.inv_rules false
                                                                  (Params.B p ^ (60 : ℕ))).2.1
                                                            ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p)
                                                                    (60 : ℕ) (Eq.refl true)).2.1
                                                              (Transcendence.Arith.Scl.chainSW
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                                          (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 10000) (1 : ℝ))
                                                                      ((10 : ℝ) ^ (4 : ℕ))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 10000)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                        ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                                                        (nat_lit 10000) (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                          (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                            (nat_lit 10))))))
                                                                  (Eq.refl true))
                                                                (Params.B_ge p))))))))))))))
                                      (Eq.refl true))))))
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (Params.B p ^ (110 : ℕ))⁻¹)
                              ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
                              (Transcendence.Arith.Scl.Pack.scaleM (Params.B p ^ (110 : ℕ))⁻¹ (nat_lit 16)
                                (Transcendence.Arith.Scl.Pack.atomM _p95))
                              _p101
                              (Transcendence.Arith.Scl.RealTerm.notLe
                                ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (Params.B p ^ (110 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.revLe
                                  (Transcendence.Arith.Scl.RealTerm.le
                                    ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (Params.B p ^ (110 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.Rules.L false
                                    ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹))
                                  (Transcendence.Arith.Scl.RealTerm.add
                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (110 : ℕ))⁻¹)
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                  (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 4)
                                    ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹)
                                    (Params.B p ^ (110 : ℕ))⁻¹
                                    ((Transcendence.Arith.Scl.Rules.mul_rules false
                                          ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹) (Params.B p)⁻¹).1
                                      ((Transcendence.Arith.Scl.Rules.mul_rules false (Params.B p ^ (60 : ℕ))⁻¹
                                            (Params.B p ^ (45 : ℕ))⁻¹).1
                                        ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (60 : ℕ))).2.1
                                          ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (60 : ℕ)
                                                  (Eq.refl true)).2.1
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                    ((10 : ℝ) ^ (4 : ℕ))
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                      (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                        (nat_lit 10) (nat_lit 1)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                (Eq.refl true))
                                              (Params.B_ge p))))
                                        ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (45 : ℕ))).2.1
                                          ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (45 : ℕ)
                                                  (Eq.refl true)).2.1
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                    ((10 : ℝ) ^ (4 : ℕ))
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                      (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                        (nat_lit 10) (nat_lit 1)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                (Eq.refl true))
                                              (Params.B_ge p)))))
                                      ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).2.1
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            ((10 : ℝ) ^ (4 : ℕ))
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p39))
                                            (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                ((10 : ℝ) ^ (4 : ℕ))
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                  false (nat_lit 10000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                    (nat_lit 1)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                            (Eq.refl true))
                                          (Params.B_ge p)))))
                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                    (Transcendence.Arith.Scl.RealTerm.add
                                      (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (110 : ℕ))⁻¹)
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                    (Transcendence.Arith.Scl.Rules.L false
                                      ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ * (Params.B p)⁻¹))
                                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p174)
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p188))
                                    (Transcendence.Arith.Scl.Pack.atomM _p178) (nat_lit 799)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 49)
                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 594) _p189)
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p182))
                                                (Transcendence.Arith.Scl.Rules.Scale.enclose false (nat_lit 5)
                                                    (nat_lit 256) (nat_lit 594) (nat_lit 595) (Eq.refl true)
                                                    (Eq.refl true)).1))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 27116)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p173))
                                                (Transcendence.Arith.Scl.Pack.atomP _p192)
                                                Transcendence.Arith.Scl.Rules.one_rule)))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 392)
                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p192))
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) _p188)
                                                Transcendence.Arith.Scl.Rules.log_two_false.1))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 799)
                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (110 : ℕ))⁻¹)
                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (110 : ℕ))))
                                                (Transcendence.Arith.Scl.Pack.atomM _p174)
                                                (Transcendence.Arith.Scl.Pack.atomM _p191)
                                                (Transcendence.Arith.Scl.Rules.inv_rules false
                                                    (Params.B p ^ (110 : ℕ))).1))))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 799)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))))
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹)
                                                (Transcendence.Arith.Scl.Pack.negM
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ)))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p190))
                                                (Transcendence.Arith.Scl.Pack.atomP _p179)
                                                (Transcendence.Arith.Scl.Rules.inv_rules false
                                                    (Params.B p ^ (60 : ℕ))).1))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 799)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))))
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))⁻¹)
                                                (Transcendence.Arith.Scl.Pack.negM
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ)))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p186))
                                                (Transcendence.Arith.Scl.Pack.atomP _p177)
                                                (Transcendence.Arith.Scl.Rules.inv_rules false
                                                    (Params.B p ^ (45 : ℕ))).1)))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 799)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                                                (Transcendence.Arith.Scl.Pack.negM
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p193)
                                                (Transcendence.Arith.Scl.Pack.atomP _p176)
                                                (Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).1))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 799)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 110)
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (110 : ℕ)))
                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)) (nat_lit 110)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p185))
                                                (Transcendence.Arith.Scl.Pack.atomP _p191)
                                                (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (110 : ℕ)
                                                        (Eq.refl true)).2.2.1)))))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 799)
                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ)))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                                                (Transcendence.Arith.Scl.Pack.atomM _p190)
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 60) _p193)
                                                (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (60 : ℕ)
                                                        (Eq.refl true)).2.2.1))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 799)
                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ)))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45)
                                                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                                                (Transcendence.Arith.Scl.Pack.atomM _p186)
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 45) _p193)
                                                (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (45 : ℕ)
                                                        (Eq.refl true)).2.2.1)))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 12799)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1))
                                                _p189 (Transcendence.Arith.Scl.Pack.atomP _p181)
                                                (Transcendence.Arith.Scl.Rules.Scale.K2 false)))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000)
                                                  (nat_lit 1))
                                                (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ)))
                                                (Transcendence.Arith.Scl.Pack.atomM _p184)
                                                (Transcendence.Arith.Scl.Pack.atomP _p175)
                                                (Transcendence.Arith.Scl.Rules.Scale.liftUnit false ((10 : ℝ) ^ (4 : ℕ))
                                                  false (nat_lit 10000) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                    (nat_lit 1)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.add
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625)
                                                    (nat_lit 1)))
                                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000)
                                                  (nat_lit 1))
                                                (Transcendence.Arith.Scl.Pack.addM
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625)
                                                    (nat_lit 1))
                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2)
                                                      (nat_lit 1))
                                                    (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p181))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p183))
                                                (Transcendence.Arith.Scl.Pack.atomP _p184)
                                                (Transcendence.Arith.Scl.Rules.Scale.Kproduct false (nat_lit 10000)
                                                  (nat_lit 4) (nat_lit 2) (nat_lit 625) (Eq.refl true) (Eq.refl true))))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1))
                                                  (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p182))
                                                (Transcendence.Arith.Scl.Pack.atomP _p183)
                                                (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 625)
                                                  (nat_lit 4) (nat_lit 5) (Eq.refl true)))))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3199)
                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ)))
                                                (Transcendence.Arith.Scl.Rules.L false (Params.B p))
                                                (Transcendence.Arith.Scl.Pack.atomM _p175) _p193
                                                (Transcendence.Arith.Scl.liftLe false ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                                  (Params.B_ge p)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                        ((10 : ℝ) ^ (4 : ℕ))
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                          (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                            (nat_lit 10) (nat_lit 1)
                                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                    (Eq.refl true)))))
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 799)
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹)
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))⁻¹))
                                                  (Transcendence.Arith.Scl.Rules.L false
                                                    ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹))
                                                  (Transcendence.Arith.Scl.Pack.addM
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹)
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (45 : ℕ))⁻¹)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p179)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p177))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p180)
                                                  ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                                            (Params.B p ^ (60 : ℕ))⁻¹
                                                                            (Params.B p ^
                                                                                (45 : ℕ))⁻¹).2.2.2.2.2.2.2.2.2.2.1
                                                    ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                          (Params.B p ^ (60 : ℕ))⁻¹ (Params.B p ^ (45 : ℕ))⁻¹).1
                                                      ((Transcendence.Arith.Scl.Rules.inv_rules false
                                                              (Params.B p ^ (60 : ℕ))).2.1
                                                        ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p)
                                                                (60 : ℕ) (Eq.refl true)).2.1
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                            (Params.B p)
                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                              Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 10000) (1 : ℝ))
                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 10000)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                    ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                      (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                        (nat_lit 10))))))
                                                              (Eq.refl true))
                                                            (Params.B_ge p))))
                                                      ((Transcendence.Arith.Scl.Rules.inv_rules false
                                                              (Params.B p ^ (45 : ℕ))).2.1
                                                        ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p)
                                                                (45 : ℕ) (Eq.refl true)).2.1
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                            (Params.B p)
                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                              Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 10000) (1 : ℝ))
                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 10000)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                    ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                      (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                        (nat_lit 10))))))
                                                              (Eq.refl true))
                                                            (Params.B_ge p))))))))
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 799)
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                    (Transcendence.Arith.Scl.Rules.L false
                                                      ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹))
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹))
                                                  (Transcendence.Arith.Scl.Rules.L false
                                                    ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹ *
                                                      (Params.B p)⁻¹))
                                                  (Transcendence.Arith.Scl.Pack.addM
                                                    (Transcendence.Arith.Scl.Rules.L false
                                                      ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹))
                                                    (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p180)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p176))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p178)
                                                  ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                                            ((Params.B p ^ (60 : ℕ))⁻¹ *
                                                                              (Params.B p ^ (45 : ℕ))⁻¹)
                                                                            (Params.B p)⁻¹).2.2.2.2.2.2.2.2.2.2.1
                                                    ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                          ((Params.B p ^ (60 : ℕ))⁻¹ * (Params.B p ^ (45 : ℕ))⁻¹)
                                                          (Params.B p)⁻¹).1
                                                      ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                            (Params.B p ^ (60 : ℕ))⁻¹ (Params.B p ^ (45 : ℕ))⁻¹).1
                                                        ((Transcendence.Arith.Scl.Rules.inv_rules false
                                                                (Params.B p ^ (60 : ℕ))).2.1
                                                          ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p)
                                                                  (60 : ℕ) (Eq.refl true)).2.1
                                                            (Transcendence.Arith.Scl.chainSW
                                                              Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                              (Params.B p)
                                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                ((10 : ℝ) ^ (4 : ℕ))
                                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                                  (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                                        (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 10000) (1 : ℝ))
                                                                    ((10 : ℝ) ^ (4 : ℕ))
                                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                      (nat_lit 10000)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                      ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                      (nat_lit 0)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                        (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                          (nat_lit 10))))))
                                                                (Eq.refl true))
                                                              (Params.B_ge p))))
                                                        ((Transcendence.Arith.Scl.Rules.inv_rules false
                                                                (Params.B p ^ (45 : ℕ))).2.1
                                                          ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p)
                                                                  (45 : ℕ) (Eq.refl true)).2.1
                                                            (Transcendence.Arith.Scl.chainSW
                                                              Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                              (Params.B p)
                                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                ((10 : ℝ) ^ (4 : ℕ))
                                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                                  (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                                        (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 10000) (1 : ℝ))
                                                                    ((10 : ℝ) ^ (4 : ℕ))
                                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                      (nat_lit 10000)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                      ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                      (nat_lit 0)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                        (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                          (nat_lit 10))))))
                                                                (Eq.refl true))
                                                              (Params.B_ge p)))))
                                                      ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).2.1
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                          (Params.B p)
                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                            Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                            (Transcendence.Arith.Scl.Pack.zeroP
                                                              (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                            (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p39))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p41)
                                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000)
                                                                  (1 : ℝ))
                                                                ((10 : ℝ) ^ (4 : ℕ))
                                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                  (nat_lit 10000)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                  ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                  (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                    (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                      (nat_lit 10))))))
                                                            (Eq.refl true))
                                                          (Params.B_ge p))))))))))))
                                    (Eq.refl true))))))))
                      (Eq.refl true))))))))))
    (Eq.refl true)
)

private def linearGain := apertureMass * Real.log q - p.B⁻¹ / 2

private lemma offset (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    charge p + (p.c * (1 + p.sigma) - p.c) * linearGain p + finish p ≤
      Real.log q * coneIntegral - (p.B ^ 110)⁻¹ := by
  have h : apertureMass * (Real.log q - slope p) ≤ p.B⁻¹ / 4 :=
    (mul_le_mul_of_nonneg_left (slope_est p hB) apertureMass_pos.le).trans
      (mul_le_of_le_one_left (by have := p.B_pos; positivity) apertureMass_le_one)
  unfold linearGain
  linear_combination account p + strip_cost p +
    mul_le_mul_of_nonneg_left h (mul_pos p.c_pos p.sigma_pos).le

private lemma output {τ : ℝ} (ht : τ ≤ 1) :
    τ * apertureMass * Real.log q - p.B⁻¹ ≤ (τ - p.c) * linearGain p := by
  have h : p.c * apertureMass * Real.log q ≤ p.B⁻¹ / 2 := by
    exact (
Classical.byContradiction
  fun (h : ¬(Params.B p ^ (60 : ℕ))⁻¹ * apertureMass * Real.log (↑q : ℝ) ≤ (Params.B p)⁻¹ / (2 : ℝ)) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 3425208267196));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (1 : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 25) (nat_lit 1)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass * Real.log (↑q : ℝ))) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass)) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false apertureMass) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ))) _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((100 : ℝ) * (↑q : ℝ))) _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((Params.B p)⁻¹ * (2 : ℝ)⁻¹)) _p17;
  let _p19 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
      _p18;
  let _p20 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 100) (nat_lit 1))
      _p19;
  let _p21 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1) (nat_lit 2)) _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.full _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.atomP _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p34 := Transcendence.Arith.Scl.Pack.Slots.cons ((100 : ℝ) * (↑q : ℝ)) _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.full _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p38 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.full _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.tail _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.tail _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.atomP _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.atomM _p51;
  let _p55 := Transcendence.Arith.Scl.Pack.atomP _p51;
  let _p56 := Transcendence.Arith.Scl.Pack.atomM _p46;
  let _p57 := Transcendence.Arith.Scl.Pack.atomM _p47;
  let _p58 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p59 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p58;
  let _p60 := Transcendence.Arith.Scl.Pack.full _p59;
  let _p61 := Transcendence.Arith.Scl.Pack.tail _p60;
  let _p62 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 676));
  let _p63 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.full _p63;
  let _p65 := Transcendence.Arith.Scl.Pack.tail _p64;
  let _p66 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p)⁻¹ * (2 : ℝ)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p67 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p)⁻¹ _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.full _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.tail _p68;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false ((100 : ℝ) * (↑q : ℝ)))
                (Transcendence.Arith.Scl.Rules.L false (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p26) _p32
                (Transcendence.Arith.Scl.liftLe false ((100 : ℝ) * (↑q : ℝ)) (Params.B p) (Params.q_bound p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((100 : ℝ) * (↑q : ℝ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p34))
                    (Transcendence.Arith.Scl.Pack.atomM _p35) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p34))
                          (Transcendence.Arith.Scl.Pack.atomP _p36)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                              (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                                    (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                    (Transcendence.Arith.Scl.Pack.atomM _p40))
                                  (Transcendence.Arith.Scl.Pack.atomP _p39)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (↑q : ℝ)) ((100 : ℝ) * (↑q : ℝ))
                        (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ) (nat_lit 100)
                          (Transcendence.Arith.Scl.Pack.atomM _p36))
                        (Transcendence.Arith.Scl.Pack.atomP _p35)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 219777174898)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p21)) _p53
                Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p50)
                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p21))
                (Transcendence.Arith.Scl.Rules.log_one_rule false)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3282435670)
                (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69) (Transcendence.Arith.Scl.Pack.atomM _p52))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) (Transcendence.Arith.Scl.Pack.atomP _p46))
                  Transcendence.Arith.Scl.Rules.log_two_false.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L false (Params.B p)) _p32)
                  (Transcendence.Arith.Scl.Pack.atomP _p41)
                  (Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p30) (Transcendence.Arith.Scl.Pack.atomM _p28)
                (Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (60 : ℕ))).1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                    (Transcendence.Arith.Scl.Rules.L false (Params.B p)))
                  (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (Params.B p)) (nat_lit 60)
                    (Transcendence.Arith.Scl.Pack.atomM _p31))
                  (Transcendence.Arith.Scl.Pack.atomP _p28)
                  (Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (60 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 24746387199)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p24)
                  (Transcendence.Arith.Scl.Pack.atomP _p27)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit false ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                    (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24746387199)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) (nat_lit 4) _p54)
                  (Transcendence.Arith.Scl.Pack.atomM _p49))
                (Transcendence.Arith.Scl.Pack.atomP _p24)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct false (nat_lit 10000) (nat_lit 4) (nat_lit 2)
                  (nat_lit 625) (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 25) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 100) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 25) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) (nat_lit 2) _p54)
                    (Transcendence.Arith.Scl.Pack.atomM _p48))
                  (Transcendence.Arith.Scl.Pack.atomP _p23)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct false (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25)
                    (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1) (nat_lit 2))
                  (Transcendence.Arith.Scl.Pack.negM
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p55)
                  (Transcendence.Arith.Scl.Pack.atomP _p22)
                  (Transcendence.Arith.Scl.Rules.Scale.Kinv false (nat_lit 2))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 98566131199)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p56 _p55
                (Transcendence.Arith.Scl.Rules.Scale.K2 false)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 24746387199)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) (nat_lit 4) _p57)
                  (Transcendence.Arith.Scl.Pack.atomP _p49)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 625) (nat_lit 4) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 25) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) (nat_lit 2) _p57)
                  (Transcendence.Arith.Scl.Pack.atomP _p48)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 25) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 386662349)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 594) _p56)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p47))
                (Transcendence.Arith.Scl.Rules.Scale.enclose false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 24746387199)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false ((10 : ℝ) ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L false (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p27) _p32
                  (Transcendence.Arith.Scl.liftLe false ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p59))
                      (Transcendence.Arith.Scl.Pack.atomM _p60) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p59))
                            (Transcendence.Arith.Scl.Pack.atomP _p61) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                            (Transcendence.Arith.Scl.Pack.atomM _p61))
                          (Transcendence.Arith.Scl.Pack.atomP _p60)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false apertureMass)
                  (Transcendence.Arith.Scl.Rules.L false (1 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p29)
                  (Transcendence.Arith.Scl.Pack.atomP _p50)
                  (Transcendence.Arith.Scl.liftLe false apertureMass (1 : ℝ) apertureMass_le_one apertureMass_pos))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
              (Transcendence.Arith.Scl.Pack.ofLT
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                  (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))))
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ)))
                  (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p42))
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p45)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p53))
                ((Transcendence.Arith.Scl.Rules.log_rules false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))).2.1
                  (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                    (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p63))
                        (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 99)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p63))
                              (Transcendence.Arith.Scl.Pack.atomP _p65)
                              (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                Transcendence.Arith.Scl.Rules.one_rule)))
                          (Transcendence.Arith.Scl.Pack.ofLT
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                              (Transcendence.Arith.Scl.Pack.atomM _p65))
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                              (Transcendence.Arith.Scl.Pack.atomP _p64))
                            Transcendence.Arith.Scl.Rules.log_two_false.1))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.liftLe false (2 : ℝ) (↑q : ℝ)
                        (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                          (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                                (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                (Transcendence.Arith.Scl.Pack.atomM _p40))
                              (Transcendence.Arith.Scl.Pack.atomP _p39)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                          (Eq.refl true))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 100) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.L false ((100 : ℝ) * (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 100) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.atomM _p45) (Transcendence.Arith.Scl.Pack.atomM _p23))
                  (Transcendence.Arith.Scl.Pack.atomP _p26)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift false ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                        (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                        (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                              (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p40))
                            (Transcendence.Arith.Scl.Pack.atomP _p39)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1) (nat_lit 2)))
                  (Transcendence.Arith.Scl.Rules.L false ((Params.B p)⁻¹ * (2 : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L false (Params.B p)⁻¹)
                    (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1) (nat_lit 2))
                    (Transcendence.Arith.Scl.Pack.atomM _p41) (Transcendence.Arith.Scl.Pack.atomM _p22))
                  (Transcendence.Arith.Scl.Pack.atomP _p25)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift false ((Params.B p)⁻¹ * (2 : ℝ)⁻¹) (Params.B p)⁻¹ false
                        (nat_lit 1) (nat_lit 2)
                        (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p)⁻¹ (2 : ℝ)⁻¹ false (nat_lit 1)
                          (nat_lit 2)
                          (Transcendence.Arith.Scl.Rules.Scale.inv (2 : ℝ) false (nat_lit 2) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))
                        (Eq.refl true)).1
                    ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                        (Params.B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p59))
                          (Transcendence.Arith.Scl.Pack.atomM _p60) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p59))
                                (Transcendence.Arith.Scl.Pack.atomP _p61) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p61))
                              (Transcendence.Arith.Scl.Pack.atomP _p60)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (Params.B_ge p))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
              (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L false ((Params.B p)⁻¹ * (2 : ℝ)⁻¹))
                (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass * Real.log (↑q : ℝ)))
                (Transcendence.Arith.Scl.Pack.atomM _p25) (Transcendence.Arith.Scl.Pack.atomP _p44)
                (Transcendence.Arith.Scl.liftLt false ((Params.B p)⁻¹ * (2 : ℝ)⁻¹)
                  ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass * Real.log (↑q : ℝ))
                  (Transcendence.Arith.Scl.Asym.realNLe ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass * Real.log (↑q : ℝ))
                    ((Params.B p)⁻¹ / (2 : ℝ)) h)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    ((Params.B p)⁻¹ * (2 : ℝ)⁻¹)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p67))
                    (Transcendence.Arith.Scl.Pack.atomM _p69) (nat_lit 1)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (Params.B p)⁻¹
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p67))
                        (Transcendence.Arith.Scl.Pack.atomP _p68)
                        ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                            (Params.B p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p59))
                              (Transcendence.Arith.Scl.Pack.atomM _p60) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p59))
                                    (Transcendence.Arith.Scl.Pack.atomP _p61) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p61))
                                  (Transcendence.Arith.Scl.Pack.atomP _p60)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                    (nat_lit 10000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                              (Eq.refl true))
                            (Params.B_ge p))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p)⁻¹
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ((Params.B p)⁻¹ * (2 : ℝ)⁻¹))
                        (Transcendence.Arith.Scl.Pack.atomM _p68)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p69))
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p)⁻¹ * (2 : ℝ)⁻¹) (Params.B p)⁻¹ false
                          (nat_lit 1) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p)⁻¹ (2 : ℝ)⁻¹ false (nat_lit 1)
                            (nat_lit 2)
                            (Transcendence.Arith.Scl.Rules.Scale.inv (2 : ℝ) false (nat_lit 2) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass * Real.log (↑q : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass))
                    (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p44)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p43)
                    (Transcendence.Arith.Scl.Pack.atomP _p42))
                  ((Transcendence.Arith.Scl.Rules.mul_rules false ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass)
                                            (Real.log (↑q : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                    (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero ((Params.B p)⁻¹ * (2 : ℝ)⁻¹)
                      ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass * Real.log (↑q : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                        ((Params.B p)⁻¹ * (2 : ℝ)⁻¹)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((Params.B p)⁻¹ * (2 : ℝ)⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p67))
                          (Transcendence.Arith.Scl.Pack.atomM _p69) (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (Params.B p)⁻¹
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p67))
                              (Transcendence.Arith.Scl.Pack.atomP _p68)
                              ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p59))
                                    (Transcendence.Arith.Scl.Pack.atomM _p60) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p59))
                                          (Transcendence.Arith.Scl.Pack.atomP _p61)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                        ((10 : ℝ) ^ (4 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p61))
                                        (Transcendence.Arith.Scl.Pack.atomP _p60)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                          (nat_lit 10000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (Params.B_ge p))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p)⁻¹
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ((Params.B p)⁻¹ * (2 : ℝ)⁻¹))
                              (Transcendence.Arith.Scl.Pack.atomM _p68)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2)
                                (Transcendence.Arith.Scl.Pack.atomP _p69))
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p)⁻¹ * (2 : ℝ)⁻¹) (Params.B p)⁻¹
                                false (nat_lit 1) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p)⁻¹ (2 : ℝ)⁻¹ false (nat_lit 1)
                                  (nat_lit 2)
                                  (Transcendence.Arith.Scl.Rules.Scale.inv (2 : ℝ) false (nat_lit 2) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                          (Eq.refl true)))
                      (Transcendence.Arith.Scl.Asym.realNLe
                        ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass * Real.log (↑q : ℝ)) ((Params.B p)⁻¹ / (2 : ℝ)) h)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 419430399)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L false ((Params.B p ^ (60 : ℕ))⁻¹ * apertureMass))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L false (Params.B p ^ (60 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.Rules.L false apertureMass))
                  (Transcendence.Arith.Scl.Pack.atomM _p43)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p30)
                    (Transcendence.Arith.Scl.Pack.atomP _p29))
                  ((Transcendence.Arith.Scl.Rules.mul_rules false (Params.B p ^ (60 : ℕ))⁻¹
                                            apertureMass).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules false (Params.B p ^ (60 : ℕ))⁻¹ apertureMass).1
                      ((Transcendence.Arith.Scl.Rules.inv_rules false (Params.B p ^ (60 : ℕ))).2.1
                        ((Transcendence.Arith.Scl.Rules.npowLit false (Params.B p) (60 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                            (Params.B p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p59))
                              (Transcendence.Arith.Scl.Pack.atomM _p60) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p59))
                                    (Transcendence.Arith.Scl.Pack.atomP _p61) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p61))
                                  (Transcendence.Arith.Scl.Pack.atomP _p60)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                    (nat_lit 10000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                              (Eq.refl true))
                            (Params.B_ge p))))
                      apertureMass_pos)))))))))
    (Eq.refl true)
)
  unfold linearGain
  have := p.B_pos
  linear_combination h +
    mul_le_mul_of_nonneg_right (le_trans (sub_le_self τ p.c_pos.le) ht)
      (show 0 ≤ p.B⁻¹ / 2 by positivity)

private lemma extrapolate {E : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) E)
    {a b t k m : ℝ} (ha : 0 < a) (hab : a < b) (hbt : b < t)
    (hu : E a ≤ k) (hl : k + (b - a) * m ≤ E b) :
    k + (t - a) * m ≤ E t := by
  have h : m ≤ (E b - E a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  have h' := (le_div_iff₀ (sub_pos.mpr hbt)).mp (h.trans
    (hc.slope_mono_adjacent ha ((ha.trans hab).trans hbt) hab hbt))
  linarith

public lemma price_secant (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B)
    {τ : ℝ} (ht : p.B⁻¹ ≤ τ) (ht' : τ ≤ 1)
    {E : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) E)
    {n : ℕ} {read : ℝ}
    (hu : E p.c ≤ n * charge p)
    (hl : n * (Real.log q * coneIntegral - (p.B ^ 110)⁻¹) ≤
      E (p.c * (1 + p.sigma)) + n * finish p)
    (he : E τ ≤ read + n * charge p) :
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤ read := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hb : p.c < p.c * (1 + p.sigma) := lt_mul_of_one_lt_right p.c_pos
    (lt_add_of_pos_right _ p.sigma_pos)
  have hbt : p.c * (1 + p.sigma) < τ := by exact (
Classical.byContradiction fun (h : ¬(Params.B p ^ (60 : ℕ))⁻¹ * ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹) < τ) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 11035981723380998668275417088));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)⁻¹) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (60 : ℕ))⁻¹ * ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹))) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹))
      _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (45 : ℕ))⁻¹ _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true τ) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.full _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.atomM _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.atomP _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.atomP _p24;
  let _p35 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p36 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.full _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p40 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (45 : ℕ))⁻¹ _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹) _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.full _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 84948));
  let _p46 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1 : ℝ)) _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p46;
  let _p48 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))⁻¹) _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.full _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 76756));
  let _p54 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))⁻¹) _p53;
  let _p55 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))) _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.full _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.tail _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 82388));
  let _p60 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))) _p59;
  let _p61 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p60;
  let _p62 := Transcendence.Arith.Scl.Pack.full _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.tail _p63;
  let _p65 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1956));
  let _p66 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p65;
  let _p67 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.full _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.tail _p68;
  let _p70 := Transcendence.Arith.Scl.Pack.tail _p69;
  let _p71 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p65;
  let _p72 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p71;
  let _p73 := Transcendence.Arith.Scl.Pack.full _p72;
  let _p74 := Transcendence.Arith.Scl.Pack.tail _p73;
  let _p75 := Transcendence.Arith.Scl.Pack.tail _p74;
  let _p76 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2468));
  let _p77 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p76;
  let _p78 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p77;
  let _p79 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p78;
  let _p80 := Transcendence.Arith.Scl.Pack.full _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.tail _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.tail _p81;
  let _p83 := Transcendence.Arith.Scl.Pack.tail _p82;
  let _p84 := Transcendence.Arith.Scl.Pack.atomM _p82;
  let _p85 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 7312));
  let _p86 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p85;
  let _p87 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p86;
  let _p88 := Transcendence.Arith.Scl.Pack.full _p87;
  let _p89 := Transcendence.Arith.Scl.Pack.tail _p88;
  let _p90 := Transcendence.Arith.Scl.Pack.tail _p89;
  let _p91 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5776));
  let _p92 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p91;
  let _p93 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p92;
  let _p94 := Transcendence.Arith.Scl.Pack.full _p93;
  let _p95 := Transcendence.Arith.Scl.Pack.tail _p94;
  let _p96 := Transcendence.Arith.Scl.Pack.tail _p95;
  let _p97 := Transcendence.Arith.Scl.Pack.atomP _p52;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1114478489957236270432255)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p29)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p26))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 927963884903072689362567166)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15)) _p33
                Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 947306716463650829867417599)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p32) (Transcendence.Arith.Scl.Pack.atomP _p28)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1208925819614629174706175)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)⁻¹)
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p34)
                (Transcendence.Arith.Scl.Pack.atomP _p25)
                (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p)).1))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1208925819614629174706175)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.atomM _p19)
                (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (60 : ℕ))).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 18446744073709551615)
              (Transcendence.Arith.Scl.Pack.ofEq ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ) (Params.B p ^ (45 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.atomM _p23)
                (Transcendence.Arith.Scl.Pack.addP _p33 (Transcendence.Arith.Scl.Pack.atomP _p18))
                (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ) (Params.B p ^ (45 : ℕ))⁻¹))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1208925819614629174706175)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 60)
                  (Transcendence.Arith.Scl.Pack.atomM _p24))
                (Transcendence.Arith.Scl.Pack.atomP _p19)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (60 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 71326623357263121307664383)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p31)
                (Transcendence.Arith.Scl.Pack.atomP _p17)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 71326623357263121307664383)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 4)
                    (Transcendence.Arith.Scl.Pack.atomM _p30))
                  (Transcendence.Arith.Scl.Pack.atomM _p27))
                (Transcendence.Arith.Scl.Pack.atomP _p31)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 285306493429052485230657535)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p29
                (Transcendence.Arith.Scl.Pack.atomP _p30) (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 71326623357263121307664383)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p26))
                (Transcendence.Arith.Scl.Pack.atomP _p27)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 71326623357263121307664383)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p17) _p34
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p36))
                    (Transcendence.Arith.Scl.Pack.atomM _p37) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                          (Transcendence.Arith.Scl.Pack.atomP _p38) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p38))
                        (Transcendence.Arith.Scl.Pack.atomP _p37)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1208925819614629174706175)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (Params.B p)⁻¹)
                (Transcendence.Arith.Scl.Rules.L true τ) (Transcendence.Arith.Scl.Pack.atomM _p25)
                (Transcendence.Arith.Scl.Pack.atomP _p16)
                (Transcendence.Arith.Scl.liftLe true (Params.B p)⁻¹ τ ht
                  ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p)).2.1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Params.B p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p36))
                        (Transcendence.Arith.Scl.Pack.atomM _p37) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                              (Transcendence.Arith.Scl.Pack.atomP _p38) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                              (Transcendence.Arith.Scl.Pack.atomM _p38))
                            (Transcendence.Arith.Scl.Pack.atomP _p37)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                              (nat_lit 10000) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                        (Eq.refl true))
                      (Params.B_ge p))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1208925819614629174706175)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true τ)
                (Transcendence.Arith.Scl.Rules.L true
                  ((Params.B p ^ (60 : ℕ))⁻¹ * ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)))
                (Transcendence.Arith.Scl.Pack.atomM _p16) (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.liftLe true τ
                  ((Params.B p ^ (60 : ℕ))⁻¹ * ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.Asym.realNLt
                    ((Params.B p ^ (60 : ℕ))⁻¹ * ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)) τ h)
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.B p)⁻¹ τ
                    ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                        (Params.B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p36))
                          (Transcendence.Arith.Scl.Pack.atomM _p37) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                                (Transcendence.Arith.Scl.Pack.atomP _p38) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p38))
                              (Transcendence.Arith.Scl.Pack.atomP _p37)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (Params.B_ge p)))
                    ht)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1208925819614629174706175)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true
                  ((Params.B p ^ (60 : ℕ))⁻¹ * ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)))
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)))
                (Transcendence.Arith.Scl.Pack.atomM _p22)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p21)
                  (Transcendence.Arith.Scl.Pack.atomP _p20))
                ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (60 : ℕ))⁻¹
                                          ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)).2.2.2.2.2.2.2.2.2.2.1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero τ
                    ((Params.B p ^ (60 : ℕ))⁻¹ * ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹))
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.B p)⁻¹ τ
                      ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (Params.B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p36))
                            (Transcendence.Arith.Scl.Pack.atomM _p37) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                                  (Transcendence.Arith.Scl.Pack.atomP _p38) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p38))
                                (Transcendence.Arith.Scl.Pack.atomP _p37)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Params.B_ge p)))
                      ht)
                    (Transcendence.Arith.Scl.Asym.realNLt
                      ((Params.B p ^ (60 : ℕ))⁻¹ * ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)) τ h)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 18446744073709551615)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                    (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)))
                  (Transcendence.Arith.Scl.RealTerm.add ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)) (nat_lit 65536)
                    (Transcendence.Arith.Scl.Pack.atomM _p20))
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p23)
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p33))
                  ((Transcendence.Arith.Scl.Rules.log_rules true ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)).2.1
                    (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                      ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p41))
                        (Transcendence.Arith.Scl.Pack.atomM _p42) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p41))
                            (Transcendence.Arith.Scl.Pack.atomP _p44) Transcendence.Arith.Scl.Rules.one_rule)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                              (Params.B p ^ (45 : ℕ))⁻¹
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p41))
                              (Transcendence.Arith.Scl.Pack.atomP _p43)
                              (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                (Params.B p ^ (45 : ℕ))⁻¹
                                ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (45 : ℕ))).2.1
                                  ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (45 : ℕ) (Eq.refl true)).2.1
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        ((10 : ℝ) ^ (4 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p36))
                                        (Transcendence.Arith.Scl.Pack.atomM _p37) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p36))
                                              (Transcendence.Arith.Scl.Pack.atomP _p38)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                            ((10 : ℝ) ^ (4 : ℕ))
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p38))
                                            (Transcendence.Arith.Scl.Pack.atomP _p37)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                              false (nat_lit 10000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                        (Eq.refl true))
                                      (Params.B_ge p))))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ) (Params.B p ^ (45 : ℕ))⁻¹)
                              ((1 : ℝ) + (Params.B p ^ (45 : ℕ))⁻¹)
                              (Transcendence.Arith.Scl.Pack.addM (1 : ℝ) (Params.B p ^ (45 : ℕ))⁻¹
                                (Transcendence.Arith.Scl.Pack.atomM _p44) (Transcendence.Arith.Scl.Pack.atomM _p43))
                              (Transcendence.Arith.Scl.Pack.atomP _p42)
                              (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ) (Params.B p ^ (45 : ℕ))⁻¹))))
                        (Eq.refl true))))))
              (Transcendence.Arith.Scl.Pack.ofLT
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (Params.B p ^ (45 : ℕ))⁻¹)
                (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.scaleM (Params.B p ^ (45 : ℕ))⁻¹ (nat_lit 18446744073709551616)
                  (Transcendence.Arith.Scl.Pack.atomM _p18))
                _p33
                (Transcendence.Arith.Scl.RealTerm.notLe (1 : ℝ)
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (Params.B p ^ (45 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.revLe
                    (Transcendence.Arith.Scl.RealTerm.le (1 : ℝ)
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (Params.B p ^ (45 : ℕ))⁻¹))
                    (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))⁻¹)
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                    (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 64) (1 : ℝ)
                      (Params.B p ^ (45 : ℕ))⁻¹ Transcendence.Arith.Scl.Rules.one_rule)
                    (Transcendence.Arith.Scl.Pack.concludeLT
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))⁻¹)
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                      (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p49)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomP _p50)))
                      (Transcendence.Arith.Scl.Pack.atomM _p51) (nat_lit 31)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLE
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                              (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))⁻¹))
                            (Transcendence.Arith.Scl.RealTerm.neg
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19125) (1 : ℝ)))
                            (Transcendence.Arith.Scl.Pack.scaleM
                              (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))⁻¹) (nat_lit 32)
                              (Transcendence.Arith.Scl.Pack.atomM _p49))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 19125)
                              (Transcendence.Arith.Scl.Pack.atomM _p52))
                            (Transcendence.Arith.Scl.Pack.concludeLE
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.RealTerm.neg
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19125) (1 : ℝ)))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                (Transcendence.Arith.Scl.Pack.atomP _p57))
                              (Transcendence.Arith.Scl.Pack.negM
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19125) (1 : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 19125)
                                  (Transcendence.Arith.Scl.Pack.atomP _p58)))
                              (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19125) (1 : ℝ))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                    (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))))
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 19125)
                                    (Transcendence.Arith.Scl.Pack.atomM _p58))
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                    (Transcendence.Arith.Scl.Pack.atomP _p56))
                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19125) (1 : ℝ))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                      (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))))
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 19125)
                                      (Transcendence.Arith.Scl.Pack.atomP _p64))
                                    (Transcendence.Arith.Scl.Pack.scaleM
                                      (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))) (nat_lit 32)
                                      (Transcendence.Arith.Scl.Pack.atomM _p63))
                                    (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 44)
                                        (Transcendence.Arith.Scl.Pack.ofLE
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                            (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425)
                                            (Transcendence.Arith.Scl.Pack.atomM _p64))
                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                            (Transcendence.Arith.Scl.Pack.atomP _p62))
                                          (Transcendence.Arith.Scl.Pack.concludeLE
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                              (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425)
                                              (Transcendence.Arith.Scl.Pack.atomP _p70))
                                            (Transcendence.Arith.Scl.Pack.scaleM
                                              (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 32)
                                              (Transcendence.Arith.Scl.Pack.atomM _p68))
                                            (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))))
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p70))
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p69))
                                                (Transcendence.Arith.Scl.Pack.concludeLE
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                    (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))))
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p75))
                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                    (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                                    (nat_lit 32) (Transcendence.Arith.Scl.Pack.atomM _p73))
                                                  (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000)
                                                          (nat_lit 1)))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p75))
                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                                        (Transcendence.Arith.Scl.Pack.atomP _p74))
                                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000)
                                                            (nat_lit 1)))
                                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p82))
                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000)
                                                            (nat_lit 1))
                                                          (nat_lit 32) (Transcendence.Arith.Scl.Pack.atomM _p83))
                                                        (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                                            (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                                (nat_lit 1))
                                                              _p84 (Transcendence.Arith.Scl.Pack.atomP _p81)
                                                              (Transcendence.Arith.Scl.chainWW (1 : ℝ)
                                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                                  (nat_lit 1))
                                                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                    (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                                                    Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                    (nat_lit 2) (nat_lit 1))
                                                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297)
                                                                (1 : ℝ))
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                                (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                  (nat_lit 625) (nat_lit 1)))
                                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 297)
                                                                _p84)
                                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p80))
                                                              (Transcendence.Arith.Scl.Pack.concludeLE
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297)
                                                                  (1 : ℝ))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                    (nat_lit 625) (nat_lit 1)))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 297)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p90))
                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                    (nat_lit 625) (nat_lit 1))
                                                                  (nat_lit 32)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p89))
                                                                (nat_lit 3)
                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 297) (1 : ℝ))
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 128)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                          (nat_lit 5) (nat_lit 1)))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 297)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p90))
                                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128)
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p88))
                                                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 297) (1 : ℝ))
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 128)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                            (nat_lit 5) (nat_lit 1)))
                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                          (nat_lit 297)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p96))
                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                            (nat_lit 5) (nat_lit 1))
                                                                          (nat_lit 128)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p94))
                                                                        (nat_lit 1)
                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                            (nat_lit 593)
                                                                            (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                (2 : ℝ))
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p96)
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p95)
                                                                              (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                                  (2 : ℝ))
                                                                                (1 : ℝ)
                                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                                    (2 : ℝ))
                                                                                  (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                                                                  Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                                          (Transcendence.Arith.Scl.Pack.ofLE
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 594)
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                (2 : ℝ)))
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 256)
                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                true (nat_lit 5) (nat_lit 1)))
                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                (2 : ℝ))
                                                                              (nat_lit 594)
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p95))
                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                              (nat_lit 256)
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p94))
                                                                            (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                true (nat_lit 5) (nat_lit 256)
                                                                                (nat_lit 594) (nat_lit 595)
                                                                                (Eq.refl true) (Eq.refl true)).1))
                                                                        (Eq.refl true))))
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 4)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                          (nat_lit 5) (nat_lit 1)))
                                                                      (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                        (nat_lit 625) (nat_lit 1))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                        (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                          (nat_lit 5) (nat_lit 1))
                                                                        (nat_lit 4)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p88))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p89)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.Kpower true
                                                                        (nat_lit 625) (nat_lit 4) (nat_lit 5)
                                                                        (Eq.refl true)))))
                                                                (Eq.refl true)))
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                (Transcendence.Arith.Scl.RealTerm.add
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                      (nat_lit 2) (nat_lit 1)))
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                    (nat_lit 625) (nat_lit 1)))
                                                                (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                  (nat_lit 10000) (nat_lit 1))
                                                                (Transcendence.Arith.Scl.Pack.addM
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                      (nat_lit 2) (nat_lit 1)))
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                    (nat_lit 625) (nat_lit 1))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                    (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                      (nat_lit 2) (nat_lit 1))
                                                                    (nat_lit 4)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p81))
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p80))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p83)
                                                                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true
                                                                  (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                                                                  (Eq.refl true) (Eq.refl true))))))
                                                        (Eq.refl true)))
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000)
                                                          (nat_lit 1))
                                                        (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                                        (Transcendence.Arith.Scl.Pack.atomM _p74)
                                                        (Transcendence.Arith.Scl.Pack.atomP _p73)
                                                        (Transcendence.Arith.Scl.Rules.Scale.liftUnit true
                                                          ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000) (nat_lit 1)
                                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                            (nat_lit 10) (nat_lit 1)
                                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))
                                                  (Eq.refl true)))
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                                  (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p69)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p68)
                                                  (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                                    (Params.B_ge p)
                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                      Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                        (Transcendence.Arith.Scl.Pack.envOf _p36))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p37) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                            Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                              (Transcendence.Arith.Scl.Pack.envOf _p36))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p38)
                                                            Transcendence.Arith.Scl.Rules.one_rule))
                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000)
                                                            (1 : ℝ))
                                                          ((10 : ℝ) ^ (4 : ℕ))
                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p38))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p37)
                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                            ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                            (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                              (nat_lit 10) (nat_lit 1)
                                                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                      (Eq.refl true))))))
                                            (Eq.refl true))))
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45)
                                            (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                                          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ)))
                                          (Transcendence.Arith.Scl.Pack.scaleM
                                            (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 45)
                                            (Transcendence.Arith.Scl.Pack.atomM _p62))
                                          (Transcendence.Arith.Scl.Pack.atomP _p63)
                                          (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (45 : ℕ)
                                                  (Eq.refl true)).2.2.1)))
                                    (Eq.refl true)))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                  (Transcendence.Arith.Scl.Pack.ofEq
                                    (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))⁻¹)
                                    (Transcendence.Arith.Scl.RealTerm.neg
                                      (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (45 : ℕ))))
                                    (Transcendence.Arith.Scl.Pack.atomM _p57) (Transcendence.Arith.Scl.Pack.atomM _p56)
                                    (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (45 : ℕ))).1)))
                              (Eq.refl true)))
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 2047)
                            (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.atomM _p50) _p97
                              (Transcendence.Arith.Scl.RealTerm.eqLe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                (1 : ℝ)
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                  Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                              (Transcendence.Arith.Scl.Pack.atomP _p51)
                              (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                                Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.log_one_rule true))))
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 17076)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48)) _p97
                              Transcendence.Arith.Scl.Rules.one_rule))))
                      (Eq.refl true))))))))))
    (Eq.refl true)
)
  have hex : n * charge p + (τ - p.c) * (n * linearGain p) ≤ E τ := by
    apply extrapolate hc p.c_pos hb hbt hu
    linear_combination hl + mul_le_mul_of_nonneg_left (offset p hB) hn
  linear_combination hex + he + mul_le_mul_of_nonneg_left (output p ht') hn

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
