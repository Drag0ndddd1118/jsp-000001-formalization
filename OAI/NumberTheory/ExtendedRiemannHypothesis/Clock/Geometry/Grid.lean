module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Basic
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Topology.UnitInterval

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

/-- Grid of time cuts including both boundaries of the output sector. -/
structure Grid (c : Frame p) where
  n : ℕ
  size : (n : ℝ) + 3 ≤ Real.exp ((p.B : ℝ) ^ 4)
  cut : Fin (n + 1) → ℝ
  mono : Monotone cut
  first : cut 0 = L p
  last : cut (Fin.last _) = H p
  small (i : Fin n) : cut i.succ - cut i.castSucc ≤ δ p
  has_openTime : c.openTime ∈ Set.range cut
  has_closeTime : c.closeTime ∈ Set.range cut

private def ramp (x : ℝ) : ℝ := Set.projIcc 0 1 zero_le_one x

private lemma ramp_mono : Monotone ramp := Set.monotone_projIcc zero_le_one

private lemma ramp_bound {x y : ℝ} (h : y ≤ x) :
    ramp x - ramp y ≤ x - y :=
  (le_abs_self _).trans ((Set.abs_projIcc_sub_projIcc zero_le_one).trans_eq
    (abs_of_nonneg (sub_nonneg.mpr h)))

private lemma interpolate {l a b h : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hbh : b ≤ h) :
    ∃ f : ℝ → ℝ, Monotone f ∧ f 0 = l ∧ f 1 = a ∧ f 2 = b ∧ f 3 = h ∧
      ∀ x y : ℝ, x ≤ y → f y - f x ≤ (h - l) * (y - x) := by
  refine ⟨fun x ↦ l + (a - l) * ramp x + (b - a) * ramp (x - 1) + (h - b) * ramp (x - 2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp
    gcongr <;> apply ramp_mono <;> linarith
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · intro x y hxy
    linarith only [
      mul_le_mul_of_nonneg_left (ramp_bound hxy) (sub_nonneg.mpr hla),
      mul_le_mul_of_nonneg_left (ramp_bound (sub_le_sub_right hxy 1)) (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left (ramp_bound (sub_le_sub_right hxy 2)) (sub_nonneg.mpr hbh)]

/-- Subdivide the three intervals determined by the two output times. -/
lemma Frame.exists_grid (c : Frame p) : Nonempty (Grid c) := by
  have hL : L p ≤ c.openTime := by linarith only [rates p, c.output_times]
  have hH : c.closeTime ≤ H p := by linarith only [rates p, c.output_times]
  obtain ⟨f, fm, f0, f1, f2, f3, hf⟩ := interpolate hL c.output_times.2.1.le hH
  let N : ℕ := p.m ^ 2
  have hN : 0 < (N : ℝ) := by exact (
Classical.byContradiction fun (h : ¬(0 : ℝ) < (↑(Params.m p ^ (2 : ℕ)) : ℝ)) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.B p ^ (500 : ℕ)) : ℝ)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.full _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.full _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.tail _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.tail _p2;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p1))
        (Transcendence.Arith.Scl.Pack.atomP _p2)
        ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
              (↑(Params.q p) : ℝ)
              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                      (Transcendence.Arith.Scl.Pack.atomP _p6) Transcendence.Arith.Scl.Rules.one_rule))
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                      (Transcendence.Arith.Scl.Pack.atomM _p6))
                    (Transcendence.Arith.Scl.Pack.atomP _p5)
                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                      (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                (Eq.refl true))
              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.ofLE (↑(Params.B p ^ (500 : ℕ)) : ℝ) Transcendence.Arith.Scl.RealTerm.zero
          (Transcendence.Arith.Scl.Pack.atomM _p7)
          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p1))
          (Transcendence.Arith.Scl.chainWW (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
            Transcendence.Arith.Scl.RealTerm.zero
            (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p) (Params.lower p).2.2.1)
            (Transcendence.Arith.Scl.RealTerm.notLt Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
              (Transcendence.Arith.Scl.revLt
                (Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ))
                Transcendence.Arith.Scl.RealTerm.zero ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                (Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.m p) : ℝ) (2 : ℕ) (Eq.refl true)).2.1
                (Transcendence.Arith.Scl.chainWW ((↑(Params.m p) : ℝ) ^ (2 : ℕ)) (↑(Params.m p ^ (2 : ℕ)) : ℝ)
                  Transcendence.Arith.Scl.RealTerm.zero
                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.m p ^ (2 : ℕ)) : ℝ) ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                    (Transcendence.Arith.Scl.Rules.nat_pow (Params.m p) (2 : ℕ)))
                  (Transcendence.Arith.Scl.Asym.realNLt (0 : ℝ) (↑(Params.m p ^ (2 : ℕ)) : ℝ) h))))))
        (Transcendence.Arith.Scl.Pack.ofEqRev ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
          (Transcendence.Arith.Scl.Pack.atomM _p2) (Transcendence.Arith.Scl.Pack.atomP _p7)
          (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))
    (Eq.refl true)
)
  refine ⟨⟨3 * N, ?_, fun i ↦ f ((i.val : ℝ) / N), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (
Classical.byContradiction
  fun (h : ¬(↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ) ≤ Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 3907172));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1000000) (nat_lit 1))
      _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((↑(Params.B p) : ℝ) ^ (4 : ℕ))) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 15625) (nat_lit 1))
      _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(1000000 : ℕ) : ℝ)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(Params.q p) : ℝ)) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.full _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.tail _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.tail _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.tail _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.tail _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.atomM _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p21 := Transcendence.Arith.Scl.Pack.atomP _p18;
  let _p22 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p23 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.full _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.atomP _p17;
  let _p27 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1844674407370955164000));
  let _p28 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p27;
  let _p29 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))) _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.B p) : ℝ) ^ (4 : ℕ)) _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.B p) : ℝ) _p31;
  let _p33 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
      _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(Params.m p) : ℝ)) _p33;
  let _p35 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Real.exp (↑(Params.B p) : ℝ))) _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.full _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.atomP _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.atomP _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 309720));
  let _p48 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (1 : ℝ)) _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p48;
  let _p50 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
      _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.full _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.tail _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.atomP _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 680));
  let _p57 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.full _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.tail _p58;
  let _p60 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 61424));
  let _p61 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ)) _p60;
  let _p62 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
      _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.full _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.tail _p63;
  let _p65 := Transcendence.Arith.Scl.Pack.tail _p64;
  let _p66 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 16124));
  let _p67 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ)) _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(Params.q p) : ℝ)) _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.full _p68;
  let _p70 := Transcendence.Arith.Scl.Pack.tail _p69;
  let _p71 := Transcendence.Arith.Scl.Pack.tail _p70;
  let _p72 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(1000000 : ℕ) : ℝ)) _p66;
  let _p73 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(Params.q p) : ℝ)) _p72;
  let _p74 := Transcendence.Arith.Scl.Pack.full _p73;
  let _p75 := Transcendence.Arith.Scl.Pack.tail _p74;
  let _p76 := Transcendence.Arith.Scl.Pack.tail _p75;
  let _p77 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1000000) (nat_lit 1))
      _p66;
  let _p78 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(1000000 : ℕ) : ℝ)) _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.full _p78;
  let _p80 := Transcendence.Arith.Scl.Pack.tail _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.tail _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 55670000));
  let _p83 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1000000) (nat_lit 1))
      _p82;
  let _p84 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p83;
  let _p85 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 15625) (nat_lit 1))
      _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.full _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.tail _p86;
  let _p88 := Transcendence.Arith.Scl.Pack.tail _p87;
  let _p89 := Transcendence.Arith.Scl.Pack.tail _p88;
  let _p90 := Transcendence.Arith.Scl.Pack.atomM _p89;
  let _p91 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1076));
  let _p92 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p91;
  let _p93 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p92;
  let _p94 := Transcendence.Arith.Scl.Pack.full _p93;
  let _p95 := Transcendence.Arith.Scl.Pack.tail _p94;
  let _p96 := Transcendence.Arith.Scl.Pack.tail _p95;
  let _p97 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 850232));
  let _p98 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 15625) (nat_lit 1))
      _p97;
  let _p99 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) _p98;
  let _p100 := Transcendence.Arith.Scl.Pack.full _p99;
  let _p101 := Transcendence.Arith.Scl.Pack.tail _p100;
  let _p102 := Transcendence.Arith.Scl.Pack.tail _p101;
  let _p103 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 503944));
  let _p104 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p103;
  let _p105 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) _p104;
  let _p106 := Transcendence.Arith.Scl.Pack.full _p105;
  let _p107 := Transcendence.Arith.Scl.Pack.tail _p106;
  let _p108 := Transcendence.Arith.Scl.Pack.tail _p107;
  let _p109 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 120892581961462917503386700));
  let _p110 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p109;
  let _p111 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.B p) : ℝ) ^ (4 : ℕ)) _p110;
  let _p112 := Transcendence.Arith.Scl.Pack.Slots.cons (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) _p111;
  let _p113 := Transcendence.Arith.Scl.Pack.Slots.cons (3 : ℝ) _p112;
  let _p114 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p113;
  let _p115 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ)) _p114;
  let _p116 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p ^ (2 : ℕ)) : ℝ) _p115;
  let _p117 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.m p) : ℝ) ^ (2 : ℕ)) _p116;
  let _p118 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
      _p117;
  let _p119 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ)) _p118;
  let _p120 := Transcendence.Arith.Scl.Pack.full _p119;
  let _p121 := Transcendence.Arith.Scl.Pack.tail _p120;
  let _p122 := Transcendence.Arith.Scl.Pack.tail _p121;
  let _p123 := Transcendence.Arith.Scl.Pack.tail _p122;
  let _p124 := Transcendence.Arith.Scl.Pack.tail _p123;
  let _p125 := Transcendence.Arith.Scl.Pack.tail _p124;
  let _p126 := Transcendence.Arith.Scl.Pack.tail _p125;
  let _p127 := Transcendence.Arith.Scl.Pack.tail _p126;
  let _p128 := Transcendence.Arith.Scl.Pack.tail _p127;
  let _p129 := Transcendence.Arith.Scl.Pack.tail _p128;
  let _p130 := Transcendence.Arith.Scl.Pack.atomP _p129;
  let _p131 := Transcendence.Arith.Scl.Pack.tail _p129;
  let _p132 := Transcendence.Arith.Scl.Pack.atomP _p122;
  let _p133 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 120892581961462917539994800));
  let _p134 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))) _p133;
  let _p135 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)) _p134;
  let _p136 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p135;
  let _p137 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ))) _p136;
  let _p138 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(Params.m p ^ (2 : ℕ)) : ℝ)) _p137;
  let _p139 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 3) (nat_lit 1)) _p138;
  let _p140 := Transcendence.Arith.Scl.Pack.Slots.cons (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))) _p139;
  let _p141 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ)) _p140;
  let _p142 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))) _p141;
  let _p143 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.B p) : ℝ) ^ (4 : ℕ)) _p142;
  let _p144 := Transcendence.Arith.Scl.Pack.Slots.cons (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) _p143;
  let _p145 := Transcendence.Arith.Scl.Pack.Slots.cons (3 : ℝ) _p144;
  let _p146 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ)) _p145;
  let _p147 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p ^ (2 : ℕ)) : ℝ) _p146;
  let _p148 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.m p) : ℝ) ^ (2 : ℕ)) _p147;
  let _p149 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
      _p148;
  let _p150 := Transcendence.Arith.Scl.Pack.full _p149;
  let _p151 := Transcendence.Arith.Scl.Pack.tail _p150;
  let _p152 := Transcendence.Arith.Scl.Pack.tail _p151;
  let _p153 := Transcendence.Arith.Scl.Pack.tail _p152;
  let _p154 := Transcendence.Arith.Scl.Pack.tail _p153;
  let _p155 := Transcendence.Arith.Scl.Pack.tail _p154;
  let _p156 := Transcendence.Arith.Scl.Pack.tail _p155;
  let _p157 := Transcendence.Arith.Scl.Pack.tail _p156;
  let _p158 := Transcendence.Arith.Scl.Pack.tail _p157;
  let _p159 := Transcendence.Arith.Scl.Pack.tail _p158;
  let _p160 := Transcendence.Arith.Scl.Pack.tail _p159;
  let _p161 := Transcendence.Arith.Scl.Pack.tail _p160;
  let _p162 := Transcendence.Arith.Scl.Pack.tail _p161;
  let _p163 := Transcendence.Arith.Scl.Pack.tail _p162;
  let _p164 := Transcendence.Arith.Scl.Pack.tail _p163;
  let _p165 := Transcendence.Arith.Scl.Pack.tail _p164;
  let _p166 := Transcendence.Arith.Scl.Pack.tail _p165;
  let _p167 := Transcendence.Arith.Scl.Pack.atomP _p166;
  let _p168 := Transcendence.Arith.Scl.Pack.atomP _p151;
  let _p169 := Transcendence.Arith.Scl.Pack.atomP _p163;
  let _p170 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 16));
  let _p171 := Transcendence.Arith.Scl.Pack.Slots.cons (3 : ℝ) _p170;
  let _p172 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ)) _p171;
  let _p173 := Transcendence.Arith.Scl.Pack.full _p172;
  let _p174 := Transcendence.Arith.Scl.Pack.tail _p173;
  let _p175 := Transcendence.Arith.Scl.Pack.tail _p174;
  let _p176 := Transcendence.Arith.Scl.Pack.atomP _p175;
  let _p177 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 669742268412));
  let _p178 := Transcendence.Arith.Scl.Pack.Slots.cons (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) _p177;
  let _p179 := Transcendence.Arith.Scl.Pack.Slots.cons (3 : ℝ) _p178;
  let _p180 := Transcendence.Arith.Scl.Pack.full _p179;
  let _p181 := Transcendence.Arith.Scl.Pack.tail _p180;
  let _p182 := Transcendence.Arith.Scl.Pack.tail _p181;
  let _p183 := Transcendence.Arith.Scl.Pack.atomP _p182;
  let _p184 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 669742268428));
  let _p185 := Transcendence.Arith.Scl.Pack.Slots.cons (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) _p184;
  let _p186 := Transcendence.Arith.Scl.Pack.Slots.cons (3 : ℝ) _p185;
  let _p187 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ)) _p186;
  let _p188 := Transcendence.Arith.Scl.Pack.full _p187;
  let _p189 := Transcendence.Arith.Scl.Pack.tail _p188;
  let _p190 := Transcendence.Arith.Scl.Pack.tail _p189;
  let _p191 := Transcendence.Arith.Scl.Pack.tail _p190;
  let _p192 := Transcendence.Arith.Scl.Pack.atomP _p191;
  let _p193 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 669746724868));
  let _p194 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L false (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))) _p193;
  let _p195 := Transcendence.Arith.Scl.Pack.Slots.cons (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))) _p194;
  let _p196 := Transcendence.Arith.Scl.Pack.full _p195;
  let _p197 := Transcendence.Arith.Scl.Pack.tail _p196;
  let _p198 := Transcendence.Arith.Scl.Pack.tail _p197;
  let _p199 := Transcendence.Arith.Scl.Pack.atomP _p198;
  let _p200 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 939262208));
  let _p201 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.B p) : ℝ) ^ (4 : ℕ)) _p200;
  let _p202 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
      _p201;
  let _p203 := Transcendence.Arith.Scl.Pack.full _p202;
  let _p204 := Transcendence.Arith.Scl.Pack.tail _p203;
  let _p205 := Transcendence.Arith.Scl.Pack.tail _p204;
  let _p206 := Transcendence.Arith.Scl.Pack.atomP _p205;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 449)
            (Transcendence.Arith.Scl.Pack.ofLE
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 594) _p19)
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p11))
              (Transcendence.Arith.Scl.Rules.Scale.enclose false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                  (Eq.refl true) (Eq.refl true)).1))
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 255092)
            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p9))
              (Transcendence.Arith.Scl.Pack.atomP _p20) Transcendence.Arith.Scl.Rules.one_rule)))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3696)
            (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69) (Transcendence.Arith.Scl.Pack.atomM _p20))
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) _p21) Transcendence.Arith.Scl.Rules.log_two_false.1))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ)))
                (Transcendence.Arith.Scl.Rules.L false ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ))
                  (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p17))
                (Transcendence.Arith.Scl.Pack.atomP _p15)
                (Transcendence.Arith.Scl.Rules.npowLit false (↑(Params.B p) : ℝ) (4 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 19199)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1000000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L false (↑(1000000 : ℕ) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p16)
                (Transcendence.Arith.Scl.Pack.atomP _p12)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit false (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000)
                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 19199)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.add
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 15625) (nat_lit 1)))
              (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 1000000) (nat_lit 1))
              (Transcendence.Arith.Scl.Pack.addM
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 15625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) (nat_lit 6)
                  (Transcendence.Arith.Scl.Pack.atomM _p14))
                (Transcendence.Arith.Scl.Pack.atomM _p13))
              (Transcendence.Arith.Scl.Pack.atomP _p16)
              (Transcendence.Arith.Scl.Rules.Scale.Kproduct false (nat_lit 1000000) (nat_lit 6) (nat_lit 2)
                (nat_lit 15625) (Eq.refl true) (Eq.refl true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 115199)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p19
                (Transcendence.Arith.Scl.Pack.atomP _p14) (Transcendence.Arith.Scl.Rules.Scale.K2 false)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 19199)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 15625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 5) (nat_lit 1)) (nat_lit 6)
                  (Transcendence.Arith.Scl.Pack.atomM _p11))
                (Transcendence.Arith.Scl.Pack.atomP _p13)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                  (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 19199)
            (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false (↑(1000000 : ℕ) : ℝ))
              (Transcendence.Arith.Scl.Rules.L false (↑(Params.q p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p12)
              (Transcendence.Arith.Scl.Pack.atomP _p10)
              (Transcendence.Arith.Scl.liftLe false (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.bounds p).1.1)
                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p23))
                  (Transcendence.Arith.Scl.Pack.atomM _p24) (nat_lit 0)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p23))
                        (Transcendence.Arith.Scl.Pack.atomP _p25) Transcendence.Arith.Scl.Rules.one_rule))
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                        (Transcendence.Arith.Scl.Pack.atomM _p25))
                      (Transcendence.Arith.Scl.Pack.atomP _p24)
                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                        (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                  (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 19199)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false (↑(Params.q p) : ℝ))
                (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p10)
                _p26
                (Transcendence.Arith.Scl.liftLe false (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                  (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.bounds p).1.2.1)
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                    (↑(Params.q p) : ℝ)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p23))
                      (Transcendence.Arith.Scl.Pack.atomM _p24) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p23))
                            (Transcendence.Arith.Scl.Pack.atomP _p25) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                            (Transcendence.Arith.Scl.Pack.atomM _p25))
                          (Transcendence.Arith.Scl.Pack.atomP _p24)
                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                            (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.bounds p).1.1)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                (Transcendence.Arith.Scl.Pack.atomM _p15)
                (Transcendence.Arith.Scl.Pack.addP _p26 (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p21))
                (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 2)
                  ((↑(Params.B p) : ℝ) ^ (4 : ℕ)) (↑(Params.B p) : ℝ)
                  ((Transcendence.Arith.Scl.Rules.npowLit false (↑(Params.B p) : ℝ) (4 : ℕ) (Eq.refl true)).2.1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                      (↑(Params.B p) : ℝ)
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                        (↑(Params.q p) : ℝ)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (↑(1000000 : ℕ) : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p23))
                          (Transcendence.Arith.Scl.Pack.atomM _p24) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p23))
                                (Transcendence.Arith.Scl.Pack.atomP _p25) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                (Transcendence.Arith.Scl.Pack.atomM _p25))
                              (Transcendence.Arith.Scl.Pack.atomP _p24)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.bounds p).1.1))
                      (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.bounds p).1.2.1)))
                  (Transcendence.Arith.Scl.Pack.concludeLE ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.B p) : ℝ)) _p42
                    (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.B p) : ℝ) (nat_lit 4)
                      (Transcendence.Arith.Scl.Pack.atomM _p39))
                    (nat_lit 24)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (1 : ℝ))
                            (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                              (nat_lit 100) (Transcendence.Arith.Scl.Pack.atomM _p40))
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70) _p45)
                            Transcendence.Arith.Scl.Rules.log_two_false.2)
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 461168601842738790329)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p35)) _p45
                              Transcendence.Arith.Scl.Rules.one_rule)))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                            (Transcendence.Arith.Scl.Pack.ofEq
                              (Transcendence.Arith.Scl.Rules.L false (Real.exp (↑(Params.B p) : ℝ))) (↑(Params.B p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.atomM _p36) (Transcendence.Arith.Scl.Pack.atomP _p39)
                              (Transcendence.Arith.Scl.Rules.exp_false (↑(Params.B p) : ℝ)).2))
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 49)
                            (Transcendence.Arith.Scl.Pack.ofEqRev ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Rules.L false (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                              (Transcendence.Arith.Scl.Pack.atomM _p41) (Transcendence.Arith.Scl.Pack.atomP _p46)
                              (Transcendence.Arith.Scl.Rules.exp_false ((↑(Params.B p) : ℝ) ^ (4 : ℕ))).2))))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 49)
                            (Transcendence.Arith.Scl.Pack.ofEq
                              (Transcendence.Arith.Scl.Rules.L false ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                (Transcendence.Arith.Scl.Rules.L false (↑(Params.m p) : ℝ)))
                              (Transcendence.Arith.Scl.Pack.atomM _p38)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2)
                                (Transcendence.Arith.Scl.Pack.atomP _p37))
                              (Transcendence.Arith.Scl.Rules.npowLit false (↑(Params.m p) : ℝ) (2 : ℕ)
                                      (Eq.refl true)).2.2.1))
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 49)
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.Rules.L false (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                              (Transcendence.Arith.Scl.Rules.L false
                                ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ)))
                              (Transcendence.Arith.Scl.Pack.atomM _p46) (Transcendence.Arith.Scl.Pack.atomP _p43)
                              (Transcendence.Arith.Scl.liftLt false (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                (Transcendence.Arith.Scl.Asym.realNLe
                                  ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                  (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))) h)
                                (Transcendence.Arith.Scl.Rules.exp_false ((↑(Params.B p) : ℝ) ^ (4 : ℕ))).1))))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                            (Transcendence.Arith.Scl.Pack.ofLE
                              (Transcendence.Arith.Scl.Rules.L false (↑(Params.m p) : ℝ))
                              (Transcendence.Arith.Scl.Rules.L false (Real.exp (↑(Params.B p) : ℝ)))
                              (Transcendence.Arith.Scl.Pack.atomM _p37) (Transcendence.Arith.Scl.Pack.atomP _p36)
                              (Transcendence.Arith.Scl.liftLe false (↑(Params.m p) : ℝ) (Real.exp (↑(Params.B p) : ℝ))
                                (Params.bounds p).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                    ((Transcendence.Arith.Scl.Rules.npowLit false (↑(Params.B p) : ℝ) (500 : ℕ)
                                            (Eq.refl true)).2.1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p23))
                                            (Transcendence.Arith.Scl.Pack.atomM _p24) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p23))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p25)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                (↑(1000000 : ℕ) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p25))
                                                (Transcendence.Arith.Scl.Pack.atomP _p24)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                  false (nat_lit 1000000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                            (Params.bounds p).1.1))
                                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                          (Params.bounds p).1.2.1)))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                      ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                      (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                  (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                    (Params.bounds p).1.2.2.1)))))
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                              (Transcendence.Arith.Scl.Pack.ofLT
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ))
                                ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 18446744073709551616)
                                  (Transcendence.Arith.Scl.Pack.atomM _p44))
                                _p42
                                (Transcendence.Arith.Scl.RealTerm.notLe ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ))
                                  (Transcendence.Arith.Scl.revLe
                                    (Transcendence.Arith.Scl.RealTerm.le ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Rules.L false ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                    (Transcendence.Arith.Scl.RealTerm.add
                                      (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                    (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 64)
                                      ((↑(Params.B p) : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                      ((Transcendence.Arith.Scl.Rules.npowLit false (↑(Params.B p) : ℝ) (4 : ℕ)
                                              (Eq.refl true)).2.1
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p23))
                                              (Transcendence.Arith.Scl.Pack.atomM _p24) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p23))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p25)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                  (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p25))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p24)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                    (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                              (Eq.refl true))
                                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                              (Params.bounds p).1.1))
                                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                            (Params.bounds p).1.2.1))))
                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                      (Transcendence.Arith.Scl.RealTerm.add
                                        (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                      (Transcendence.Arith.Scl.Rules.L false ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p53)
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                          (Transcendence.Arith.Scl.Pack.atomP _p52)))
                                      (Transcendence.Arith.Scl.Pack.atomM _p51) (nat_lit 639)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 639)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                              Transcendence.Arith.Scl.RealTerm.zero
                                              (Transcendence.Arith.Scl.Pack.atomM _p53)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p50))
                                              (Transcendence.Arith.Scl.RealTerm.eqLe
                                                (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                                Transcendence.Arith.Scl.RealTerm.zero
                                                (Transcendence.Arith.Scl.Rules.log_one_rule false))))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 4095)
                                            (Transcendence.Arith.Scl.Pack.ofLT
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (1 : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 10)
                                                (Transcendence.Arith.Scl.Pack.atomM _p52))
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 7) _p55)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (1 : ℝ))
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p58))
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 7)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p59))
                                                (nat_lit 9)
                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 100)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p58))
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p59))
                                                  Transcendence.Arith.Scl.Rules.log_two_false.2)
                                                (Eq.refl true)))))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                            (Transcendence.Arith.Scl.Pack.ofLT
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) (1 : ℝ))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                (Transcendence.Arith.Scl.Rules.L false ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 3519)
                                                (Transcendence.Arith.Scl.Pack.atomM _p54))
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                                (Transcendence.Arith.Scl.Pack.atomP _p51))
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) (1 : ℝ))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                  (Transcendence.Arith.Scl.Rules.L false
                                                    ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3519)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p65))
                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                  (Transcendence.Arith.Scl.Rules.L false
                                                    ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                  (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomM _p63))
                                                (nat_lit 3)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) (1 : ℝ))
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                        (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ)))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 3519)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                        (Transcendence.Arith.Scl.Pack.atomP _p64))
                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) (1 : ℝ))
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                          (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ)))
                                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3519)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p71))
                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                          (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ))
                                                          (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomM _p70))
                                                        (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519)
                                                              (1 : ℝ))
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                              (Transcendence.Arith.Scl.Rules.L false
                                                                (↑(Params.q p) : ℝ)))
                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 3519)
                                                              (Transcendence.Arith.Scl.Pack.atomM _p71))
                                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                              (Transcendence.Arith.Scl.Pack.atomP _p69))
                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519)
                                                                (1 : ℝ))
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  (↑(Params.q p) : ℝ)))
                                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3519)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p76))
                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  (↑(Params.q p) : ℝ))
                                                                (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomM _p74))
                                                              (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519)
                                                                    (1 : ℝ))
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                                    (Transcendence.Arith.Scl.Rules.L false
                                                                      (↑(1000000 : ℕ) : ℝ)))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 3519)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p76))
                                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p75))
                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 3519) (1 : ℝ))
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 256)
                                                                      (Transcendence.Arith.Scl.Rules.L false
                                                                        (↑(1000000 : ℕ) : ℝ)))
                                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3519)
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p81))
                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                      (Transcendence.Arith.Scl.Rules.L false
                                                                        (↑(1000000 : ℕ) : ℝ))
                                                                      (nat_lit 256)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p79))
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 3519) (1 : ℝ))
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 256)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K false
                                                                            (nat_lit 1000000) (nat_lit 1)))
                                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                          (nat_lit 3519)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p81))
                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                          (nat_lit 256)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p80))
                                                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 3519) (1 : ℝ))
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 256)
                                                                            (Transcendence.Arith.Scl.Rules.Scale.K false
                                                                              (nat_lit 1000000) (nat_lit 1)))
                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                            (nat_lit 3519)
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p89))
                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                            (Transcendence.Arith.Scl.Rules.Scale.K false
                                                                              (nat_lit 1000000) (nat_lit 1))
                                                                            (nat_lit 256)
                                                                            (Transcendence.Arith.Scl.Pack.atomM _p88))
                                                                          (nat_lit 2499)
                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                              (nat_lit 38399)
                                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 69) (1 : ℝ))
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 100)
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                    false (nat_lit 2) (nat_lit 1)))
                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                  (1 : ℝ) (nat_lit 69) _p90)
                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                  (nat_lit 100)
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p87))
                                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 69) (1 : ℝ))
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 100)
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                      false (nat_lit 2) (nat_lit 1)))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                    (nat_lit 69)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p96))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                      false (nat_lit 2) (nat_lit 1))
                                                                                    (nat_lit 100)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p94))
                                                                                  (nat_lit 0)
                                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                        (nat_lit 69) (1 : ℝ))
                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                        (nat_lit 100)
                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                          false (2 : ℝ)))
                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                        (1 : ℝ) (nat_lit 69)
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p96))
                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                        (nat_lit 100)
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p95))
                                                                                      Transcendence.Arith.Scl.Rules.log_two_false.1)
                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                      (nat_lit 99)
                                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                          false (2 : ℝ))
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                          false (nat_lit 2) (nat_lit 1))
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p95)
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p94)
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K2
                                                                                          false))))
                                                                                  (Eq.refl true))))
                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                (nat_lit 99)
                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 61479) (1 : ℝ))
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 6400)
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                      false (nat_lit 15625)
                                                                                      (nat_lit 1)))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (1 : ℝ) (nat_lit 61479) _p90)
                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                    (nat_lit 6400)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p86))
                                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 61479) (1 : ℝ))
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 6400)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                        false (nat_lit 15625)
                                                                                        (nat_lit 1)))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                      (nat_lit 61479)
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p102))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                        false (nat_lit 15625)
                                                                                        (nat_lit 1))
                                                                                      (nat_lit 6400)
                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                        _p101))
                                                                                    (nat_lit 1)
                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                        (nat_lit 5)
                                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 20493) (1 : ℝ))
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 12800)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              false (nat_lit 5)
                                                                                              (nat_lit 1)))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                            (1 : ℝ) (nat_lit 20493)
                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                              _p102))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                                            (nat_lit 12800)
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p100))
                                                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                              (nat_lit 20493) (1 : ℝ))
                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                              (nat_lit 12800)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                false (nat_lit 5)
                                                                                                (nat_lit 1)))
                                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                                              (nat_lit 20493)
                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                _p108))
                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                false (nat_lit 5)
                                                                                                (nat_lit 1))
                                                                                              (nat_lit 12800)
                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                _p106))
                                                                                            (nat_lit 1)
                                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                (nat_lit 593)
                                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 69)
                                                                                                    (1 : ℝ))
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 100)
                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                      false (2 : ℝ)))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                    (1 : ℝ) (nat_lit 69)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                      _p108))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                    (nat_lit 100)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                      _p107))
                                                                                                  Transcendence.Arith.Scl.Rules.log_two_false.1))
                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                (nat_lit 99)
                                                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 594)
                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                      false (2 : ℝ)))
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 256)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      false (nat_lit 5)
                                                                                                      (nat_lit 1)))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                      false (2 : ℝ))
                                                                                                    (nat_lit 594)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                      _p107))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                    (nat_lit 256)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                      _p106))
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                                      false (nat_lit 5)
                                                                                                      (nat_lit 256)
                                                                                                      (nat_lit 594)
                                                                                                      (nat_lit 595)
                                                                                                      (Eq.refl true)
                                                                                                      (Eq.refl
                                                                                                        true)).1)))
                                                                                            (Eq.refl true))))
                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                        (nat_lit 12799)
                                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 6)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              false (nat_lit 5)
                                                                                              (nat_lit 1)))
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            false (nat_lit 15625)
                                                                                            (nat_lit 1))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              false (nat_lit 5)
                                                                                              (nat_lit 1))
                                                                                            (nat_lit 6)
                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                              _p100))
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p101)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.Kpower
                                                                                            false (nat_lit 15625)
                                                                                            (nat_lit 6) (nat_lit 5)
                                                                                            (Eq.refl true)))))
                                                                                    (Eq.refl true))))
                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                (nat_lit 639999)
                                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 6)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                        false (nat_lit 2) (nat_lit 1)))
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                      false (nat_lit 15625)
                                                                                      (nat_lit 1)))
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                    false (nat_lit 1000000) (nat_lit 1))
                                                                                  (Transcendence.Arith.Scl.Pack.addM
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 6)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                        false (nat_lit 2) (nat_lit 1)))
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                      false (nat_lit 15625) (nat_lit 1))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                        false (nat_lit 2) (nat_lit 1))
                                                                                      (nat_lit 6)
                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                        _p87))
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p86))
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p88)
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct
                                                                                    false (nat_lit 1000000) (nat_lit 6)
                                                                                    (nat_lit 2) (nat_lit 15625)
                                                                                    (Eq.refl true) (Eq.refl true))))))
                                                                          (Eq.refl true)))
                                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K false
                                                                            (nat_lit 1000000) (nat_lit 1))
                                                                          (Transcendence.Arith.Scl.Rules.L false
                                                                            (↑(1000000 : ℕ) : ℝ))
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p80)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p79)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.liftUnit
                                                                            false (↑(1000000 : ℕ) : ℝ) false
                                                                            (nat_lit 1000000) (nat_lit 1)
                                                                            (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                              (1000000 : ℕ))))))
                                                                    (Eq.refl true)))
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                    (Transcendence.Arith.Scl.Rules.L false
                                                                      (↑(1000000 : ℕ) : ℝ))
                                                                    (Transcendence.Arith.Scl.Rules.L false
                                                                      (↑(Params.q p) : ℝ))
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p75)
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p74)
                                                                    (Transcendence.Arith.Scl.liftLe false
                                                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ)
                                                                        (Params.q p) (Params.bounds p).1.1)
                                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                        (↑(1000000 : ℕ) : ℝ)
                                                                        (Transcendence.Arith.Scl.Pack.zeroP
                                                                          (Transcendence.Arith.Scl.Pack.envOf _p23))
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p24)
                                                                        (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                            (nat_lit 999999)
                                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                                              (1 : ℝ)
                                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                                (Transcendence.Arith.Scl.Pack.envOf
                                                                                  _p23))
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p25)
                                                                              Transcendence.Arith.Scl.Rules.one_rule))
                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 1000000) (1 : ℝ))
                                                                            (↑(1000000 : ℕ) : ℝ)
                                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                              (nat_lit 1000000)
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p25))
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p24)
                                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                              (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                                                              (nat_lit 1000000) (nat_lit 0)
                                                                              (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                (1000000 : ℕ)))))
                                                                        (Eq.refl true))))))
                                                              (Eq.refl true)))
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                              (Transcendence.Arith.Scl.Rules.L false
                                                                (↑(Params.q p) : ℝ))
                                                              (Transcendence.Arith.Scl.Rules.L false
                                                                (↑(Params.B p) : ℝ))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p69)
                                                              (Transcendence.Arith.Scl.Pack.atomP _p70)
                                                              (Transcendence.Arith.Scl.liftLe false (↑(Params.q p) : ℝ)
                                                                (↑(Params.B p) : ℝ)
                                                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p)
                                                                  (Params.B p) (Params.bounds p).1.2.1)
                                                                (Transcendence.Arith.Scl.chainSW
                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                    (↑(1000000 : ℕ) : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p23))
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p24)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                                            (Transcendence.Arith.Scl.Pack.envOf _p23))
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p25)
                                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 1000000) (1 : ℝ))
                                                                        (↑(1000000 : ℕ) : ℝ)
                                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                          (nat_lit 1000000)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p25))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p24)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                          (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                                                          (nat_lit 1000000) (nat_lit 0)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                            (1000000 : ℕ)))))
                                                                    (Eq.refl true))
                                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ)
                                                                    (Params.q p) (Params.bounds p).1.1))))))
                                                        (Eq.refl true))))
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                        (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ)))
                                                      (Transcendence.Arith.Scl.Rules.L false
                                                        ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                        (Transcendence.Arith.Scl.Rules.L false (↑(Params.B p) : ℝ))
                                                        (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p64))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p63)
                                                      (Transcendence.Arith.Scl.Rules.npowLit false (↑(Params.B p) : ℝ)
                                                              (4 : ℕ) (Eq.refl true)).2.2.1)))
                                                (Eq.refl true))))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 6517)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p50))
                                              _p55 Transcendence.Arith.Scl.Rules.one_rule))))
                                      (Eq.refl true))))))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 49)
                              (Transcendence.Arith.Scl.Pack.ofLE
                                (Transcendence.Arith.Scl.Rules.L false
                                  ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ)))
                                (Transcendence.Arith.Scl.RealTerm.add
                                  (Transcendence.Arith.Scl.Rules.L false ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                (Transcendence.Arith.Scl.Pack.atomM _p43)
                                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p38)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2)
                                    (Transcendence.Arith.Scl.Pack.atomP _p40)))
                                (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 2)
                                  ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ)) ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                                  (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                    (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                    ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                    (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                      (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                      (Transcendence.Arith.Scl.Rules.exp_false ((↑(Params.B p) : ℝ) ^ (4 : ℕ))).1)
                                    (Transcendence.Arith.Scl.Asym.realNLe
                                      ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                      (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))) h))
                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                    ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
                                    (Transcendence.Arith.Scl.Pack.atomP _p120)
                                    (Transcendence.Arith.Scl.Pack.scaleM ((↑(Params.m p) : ℝ) ^ (2 : ℕ)) (nat_lit 4)
                                      (Transcendence.Arith.Scl.Pack.atomM _p122))
                                    (nat_lit 24)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 32767)
                                            (Transcendence.Arith.Scl.Pack.ofLT
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (1 : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 100)
                                                (Transcendence.Arith.Scl.Pack.atomM _p125))
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70) _p130)
                                              Transcendence.Arith.Scl.Rules.log_two_false.2))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 30223145490365729339146164)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p119))
                                              _p130 Transcendence.Arith.Scl.Rules.one_rule)))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                              (Transcendence.Arith.Scl.Rules.L false
                                                (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                                              (Transcendence.Arith.Scl.Pack.atomM _p128)
                                              (Transcendence.Arith.Scl.Pack.atomP _p131)
                                              (Transcendence.Arith.Scl.Rules.exp_false
                                                  ((↑(Params.B p) : ℝ) ^ (4 : ℕ))).2))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                                (Transcendence.Arith.Scl.RealTerm.add
                                                  (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) (3 : ℝ))
                                                (Transcendence.Arith.Scl.Pack.atomM _p120)
                                                (Transcendence.Arith.Scl.Pack.addP
                                                  (Transcendence.Arith.Scl.Pack.atomP _p127)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p126))
                                                (Transcendence.Arith.Scl.Rules.add_rule
                                                  (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) (3 : ℝ))))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                              (Transcendence.Arith.Scl.Pack.ofEq (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)
                                                ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                (Transcendence.Arith.Scl.Pack.atomM _p127)
                                                (Transcendence.Arith.Scl.Pack.atomP _p124)
                                                (Transcendence.Arith.Scl.Rules.nat_mul (3 : ℕ)
                                                  (Params.m p ^ (2 : ℕ))))))))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                            (Transcendence.Arith.Scl.Pack.ofEq (3 : ℝ)
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (1 : ℝ))
                                              (Transcendence.Arith.Scl.Pack.atomM _p126)
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p130)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear (3 : ℝ) (1 : ℝ) false
                                                (nat_lit 3) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3)))))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                                                  (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                (Transcendence.Arith.Scl.Pack.atomM _p124)
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p123))
                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                  ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                  (↑(Params.m p ^ (2 : ℕ)) : ℝ) false (nat_lit 3) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.left (↑(3 : ℕ) : ℝ)
                                                    (↑(Params.m p ^ (2 : ℕ)) : ℝ) false (nat_lit 3) (nat_lit 1)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (3 : ℕ))))))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 74)
                                              (Transcendence.Arith.Scl.Pack.ofEq (↑(Params.m p ^ (2 : ℕ)) : ℝ)
                                                ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                                                (Transcendence.Arith.Scl.Pack.atomM _p123) _p132
                                                (Transcendence.Arith.Scl.Rules.nat_pow (Params.m p) (2 : ℕ))))))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                            (Transcendence.Arith.Scl.Pack.ofLT
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                                                (Transcendence.Arith.Scl.Rules.L false ((↑(Params.m p) : ℝ) ^ (2 : ℕ))))
                                              (Transcendence.Arith.Scl.RealTerm.add ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.L false ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
                                                (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p121))
                                              (Transcendence.Arith.Scl.Pack.addP _p132
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p130))
                                              ((Transcendence.Arith.Scl.Rules.log_rules false
                                                      ((↑(Params.m p) : ℝ) ^ (2 : ℕ))).2.1
                                                (Transcendence.Arith.Scl.Rules.powEvenRules (↑(Params.m p) : ℝ) (2 : ℕ)
                                                    (Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616)
                                                  (1 : ℝ))
                                                ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                  (nat_lit 18446744073709551616)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p129))
                                                (Transcendence.Arith.Scl.Pack.atomP _p128)
                                                (Transcendence.Arith.Scl.RealTerm.notLe ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616)
                                                    (1 : ℝ))
                                                  (Transcendence.Arith.Scl.revLe
                                                    (Transcendence.Arith.Scl.RealTerm.le ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                        (nat_lit 18446744073709551616) (1 : ℝ)))
                                                    (Transcendence.Arith.Scl.Rules.L false
                                                      ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                    (Transcendence.Arith.Scl.RealTerm.add
                                                      (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                                    (Transcendence.Arith.Scl.Rules.compareLe false false false
                                                      (nat_lit 0) (nat_lit 64) ((↑(Params.B p) : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                      ((Transcendence.Arith.Scl.Rules.npowLit false (↑(Params.B p) : ℝ)
                                                              (4 : ℕ) (Eq.refl true)).2.1
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                          (↑(Params.B p) : ℝ)
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                            (↑(Params.q p) : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                              Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                (Transcendence.Arith.Scl.Pack.envOf _p23))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p24) (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p23))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p25)
                                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 1000000) (1 : ℝ))
                                                                  (↑(1000000 : ℕ) : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 1000000)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p25))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p24)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                    (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                      (1000000 : ℕ)))))
                                                              (Eq.refl true))
                                                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ)
                                                              (Params.q p) (Params.bounds p).1.1))
                                                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                            (Params.bounds p).1.2.1))))
                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                      (Transcendence.Arith.Scl.RealTerm.add
                                                        (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                                      (Transcendence.Arith.Scl.Rules.L false
                                                        ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                      (Transcendence.Arith.Scl.Pack.addP
                                                        (Transcendence.Arith.Scl.Pack.atomP _p53)
                                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p52)))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p51) (nat_lit 639)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 639)
                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                              (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                              (Transcendence.Arith.Scl.Pack.atomM _p53)
                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                (Transcendence.Arith.Scl.Pack.envOf _p50))
                                                              (Transcendence.Arith.Scl.RealTerm.eqLe
                                                                (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                (Transcendence.Arith.Scl.Rules.log_one_rule false))))
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 4095)
                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7)
                                                                (1 : ℝ))
                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                                (nat_lit 10) (Transcendence.Arith.Scl.Pack.atomM _p52))
                                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 7) _p55)
                                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7)
                                                                  (1 : ℝ))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p58))
                                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 7)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p59))
                                                                (nat_lit 9)
                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70)
                                                                    (1 : ℝ))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                                    (nat_lit 100)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p58))
                                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70)
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p59))
                                                                  Transcendence.Arith.Scl.Rules.log_two_false.2)
                                                                (Eq.refl true)))))
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519)
                                                                (1 : ℝ))
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                (nat_lit 3519)
                                                                (Transcendence.Arith.Scl.Pack.atomM _p54))
                                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p51))
                                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519)
                                                                  (1 : ℝ))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                                  (Transcendence.Arith.Scl.Rules.L false
                                                                    ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3519)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p65))
                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                  (Transcendence.Arith.Scl.Rules.L false
                                                                    ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                                  (nat_lit 64)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p63))
                                                                (nat_lit 3)
                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 3519) (1 : ℝ))
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 256)
                                                                        (Transcendence.Arith.Scl.Rules.L false
                                                                          (↑(Params.B p) : ℝ)))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 3519)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p64))
                                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 3519) (1 : ℝ))
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 256)
                                                                          (Transcendence.Arith.Scl.Rules.L false
                                                                            (↑(Params.B p) : ℝ)))
                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                          (nat_lit 3519)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p71))
                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                          (Transcendence.Arith.Scl.Rules.L false
                                                                            (↑(Params.B p) : ℝ))
                                                                          (nat_lit 256)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p70))
                                                                        (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 3519) (1 : ℝ))
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 256)
                                                                              (Transcendence.Arith.Scl.Rules.L false
                                                                                (↑(Params.q p) : ℝ)))
                                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                              (nat_lit 3519)
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p71))
                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                              (nat_lit 256)
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p69))
                                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 3519) (1 : ℝ))
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 256)
                                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                                  (↑(Params.q p) : ℝ)))
                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                (nat_lit 3519)
                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                  _p76))
                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                                  (↑(Params.q p) : ℝ))
                                                                                (nat_lit 256)
                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                  _p74))
                                                                              (nat_lit 0)
                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 3519) (1 : ℝ))
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 256)
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      false (↑(1000000 : ℕ) : ℝ)))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (1 : ℝ) (nat_lit 3519)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p76))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                    (nat_lit 256)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p75))
                                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 3519) (1 : ℝ))
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 256)
                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                        false (↑(1000000 : ℕ) : ℝ)))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                      (nat_lit 3519)
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p81))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                        false (↑(1000000 : ℕ) : ℝ))
                                                                                      (nat_lit 256)
                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                        _p79))
                                                                                    (nat_lit 0)
                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 3519) (1 : ℝ))
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 256)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            false (nat_lit 1000000)
                                                                                            (nat_lit 1)))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                          (1 : ℝ) (nat_lit 3519)
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p81))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                          (nat_lit 256)
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p80))
                                                                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 3519) (1 : ℝ))
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 256)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              false (nat_lit 1000000)
                                                                                              (nat_lit 1)))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                                            (nat_lit 3519)
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p89))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              false (nat_lit 1000000)
                                                                                              (nat_lit 1))
                                                                                            (nat_lit 256)
                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                              _p88))
                                                                                          (nat_lit 2499)
                                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                                              (nat_lit 38399)
                                                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 69) (1 : ℝ))
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 100)
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    false (nat_lit 2)
                                                                                                    (nat_lit 1)))
                                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                  (1 : ℝ) (nat_lit 69)
                                                                                                  _p90)
                                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                  (nat_lit 100)
                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                    _p87))
                                                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 69)
                                                                                                    (1 : ℝ))
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 100)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      false (nat_lit 2)
                                                                                                      (nat_lit 1)))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                    (nat_lit 69)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                      _p96))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      false (nat_lit 2)
                                                                                                      (nat_lit 1))
                                                                                                    (nat_lit 100)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                      _p94))
                                                                                                  (nat_lit 0)
                                                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                        (nat_lit 69)
                                                                                                        (1 : ℝ))
                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                        (nat_lit 100)
                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                          false
                                                                                                          (2 : ℝ)))
                                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                        (1 : ℝ)
                                                                                                        (nat_lit 69)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                          _p96))
                                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                        (nat_lit 100)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                          _p95))
                                                                                                      Transcendence.Arith.Scl.Rules.log_two_false.1)
                                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                                      (nat_lit 99)
                                                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                          false (2 : ℝ))
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                          false
                                                                                                          (nat_lit 2)
                                                                                                          (nat_lit 1))
                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                          _p95)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                          _p94)
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K2
                                                                                                          false))))
                                                                                                  (Eq.refl true))))
                                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                (nat_lit 99)
                                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 61479)
                                                                                                    (1 : ℝ))
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 6400)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      false
                                                                                                      (nat_lit 15625)
                                                                                                      (nat_lit 1)))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                    (1 : ℝ)
                                                                                                    (nat_lit 61479)
                                                                                                    _p90)
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                    (nat_lit 6400)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                      _p86))
                                                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 61479)
                                                                                                      (1 : ℝ))
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 6400)
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        false
                                                                                                        (nat_lit 15625)
                                                                                                        (nat_lit 1)))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                      (nat_lit 61479)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                        _p102))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        false
                                                                                                        (nat_lit 15625)
                                                                                                        (nat_lit 1))
                                                                                                      (nat_lit 6400)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                        _p101))
                                                                                                    (nat_lit 1)
                                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                                        (nat_lit 5)
                                                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                            (nat_lit
                                                                                                              20493)
                                                                                                            (1 : ℝ))
                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                            (nat_lit
                                                                                                              12800)
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                              false
                                                                                                              (nat_lit
                                                                                                                5)
                                                                                                              (nat_lit
                                                                                                                1)))
                                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                            (1 : ℝ)
                                                                                                            (nat_lit
                                                                                                              20493)
                                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                                              _p102))
                                                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                            (nat_lit
                                                                                                              12800)
                                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                                              _p100))
                                                                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                              (nat_lit
                                                                                                                20493)
                                                                                                              (1 : ℝ))
                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                              (nat_lit
                                                                                                                12800)
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                false
                                                                                                                (nat_lit
                                                                                                                  5)
                                                                                                                (nat_lit
                                                                                                                  1)))
                                                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                              (nat_lit
                                                                                                                20493)
                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                _p108))
                                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                false
                                                                                                                (nat_lit
                                                                                                                  5)
                                                                                                                (nat_lit
                                                                                                                  1))
                                                                                                              (nat_lit
                                                                                                                12800)
                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                _p106))
                                                                                                            (nat_lit 1)
                                                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                                (nat_lit
                                                                                                                  593)
                                                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                    (nat_lit
                                                                                                                      69)
                                                                                                                    (1 :
                                                                                                                      ℝ))
                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                    (nat_lit
                                                                                                                      100)
                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                      false
                                                                                                                      (2 :
                                                                                                                        ℝ)))
                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                    (1 :
                                                                                                                      ℝ)
                                                                                                                    (nat_lit
                                                                                                                      69)
                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                      _p108))
                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                    (nat_lit
                                                                                                                      100)
                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                      _p107))
                                                                                                                  Transcendence.Arith.Scl.Rules.log_two_false.1))
                                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                                (nat_lit
                                                                                                                  99)
                                                                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                    (nat_lit
                                                                                                                      594)
                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                      false
                                                                                                                      (2 :
                                                                                                                        ℝ)))
                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                    (nat_lit
                                                                                                                      256)
                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                      false
                                                                                                                      (nat_lit
                                                                                                                        5)
                                                                                                                      (nat_lit
                                                                                                                        1)))
                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                      false
                                                                                                                      (2 :
                                                                                                                        ℝ))
                                                                                                                    (nat_lit
                                                                                                                      594)
                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                      _p107))
                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                    (nat_lit
                                                                                                                      256)
                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                      _p106))
                                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                                                      false
                                                                                                                      (nat_lit
                                                                                                                        5)
                                                                                                                      (nat_lit
                                                                                                                        256)
                                                                                                                      (nat_lit
                                                                                                                        594)
                                                                                                                      (nat_lit
                                                                                                                        595)
                                                                                                                      (Eq.refl
                                                                                                                        true)
                                                                                                                      (Eq.refl
                                                                                                                        true)).1)))
                                                                                                            (Eq.refl
                                                                                                              true))))
                                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                                        (nat_lit 12799)
                                                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                            (nat_lit 6)
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                              false
                                                                                                              (nat_lit
                                                                                                                5)
                                                                                                              (nat_lit
                                                                                                                1)))
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                            false
                                                                                                            (nat_lit
                                                                                                              15625)
                                                                                                            (nat_lit 1))
                                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                              false
                                                                                                              (nat_lit
                                                                                                                5)
                                                                                                              (nat_lit
                                                                                                                1))
                                                                                                            (nat_lit 6)
                                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                                              _p100))
                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                            _p101)
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.Kpower
                                                                                                            false
                                                                                                            (nat_lit
                                                                                                              15625)
                                                                                                            (nat_lit 6)
                                                                                                            (nat_lit 5)
                                                                                                            (Eq.refl
                                                                                                              true)))))
                                                                                                    (Eq.refl true))))
                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                (nat_lit 639999)
                                                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 6)
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        false
                                                                                                        (nat_lit 2)
                                                                                                        (nat_lit 1)))
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      false
                                                                                                      (nat_lit 15625)
                                                                                                      (nat_lit 1)))
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    false
                                                                                                    (nat_lit 1000000)
                                                                                                    (nat_lit 1))
                                                                                                  (Transcendence.Arith.Scl.Pack.addM
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 6)
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        false
                                                                                                        (nat_lit 2)
                                                                                                        (nat_lit 1)))
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      false
                                                                                                      (nat_lit 15625)
                                                                                                      (nat_lit 1))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        false
                                                                                                        (nat_lit 2)
                                                                                                        (nat_lit 1))
                                                                                                      (nat_lit 6)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                        _p87))
                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                      _p86))
                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                    _p88)
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct
                                                                                                    false
                                                                                                    (nat_lit 1000000)
                                                                                                    (nat_lit 6)
                                                                                                    (nat_lit 2)
                                                                                                    (nat_lit 15625)
                                                                                                    (Eq.refl true)
                                                                                                    (Eq.refl true))))))
                                                                                          (Eq.refl true)))
                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                        (nat_lit 255)
                                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            false (nat_lit 1000000)
                                                                                            (nat_lit 1))
                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                            false (↑(1000000 : ℕ) : ℝ))
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p80)
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p79)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.liftUnit
                                                                                            false (↑(1000000 : ℕ) : ℝ)
                                                                                            false (nat_lit 1000000)
                                                                                            (nat_lit 1)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                              (1000000 : ℕ))))))
                                                                                    (Eq.refl true)))
                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                  (nat_lit 255)
                                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      false (↑(1000000 : ℕ) : ℝ))
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      false (↑(Params.q p) : ℝ))
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p75)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p74)
                                                                                    (Transcendence.Arith.Scl.liftLe
                                                                                      false (↑(1000000 : ℕ) : ℝ)
                                                                                      (↑(Params.q p) : ℝ)
                                                                                      (Transcendence.Arith.Scl.Asym.natLe
                                                                                        (1000000 : ℕ) (Params.q p)
                                                                                        (Params.bounds p).1.1)
                                                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                                        (↑(1000000 : ℕ) : ℝ)
                                                                                        (Transcendence.Arith.Scl.Pack.zeroP
                                                                                          (Transcendence.Arith.Scl.Pack.envOf
                                                                                            _p23))
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p24)
                                                                                        (nat_lit 0)
                                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                            (nat_lit 999999)
                                                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                                                              (1 : ℝ)
                                                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                                                (Transcendence.Arith.Scl.Pack.envOf
                                                                                                  _p23))
                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                _p25)
                                                                                              Transcendence.Arith.Scl.Rules.one_rule))
                                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                              (nat_lit 1000000) (1 : ℝ))
                                                                                            (↑(1000000 : ℕ) : ℝ)
                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                              (1 : ℝ) (nat_lit 1000000)
                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                _p25))
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p24)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                              (↑(1000000 : ℕ) : ℝ)
                                                                                              (1 : ℝ) false
                                                                                              (nat_lit 1000000)
                                                                                              (nat_lit 0)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                (1000000 : ℕ)))))
                                                                                        (Eq.refl true))))))
                                                                              (Eq.refl true)))
                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                            (nat_lit 255)
                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                              (Transcendence.Arith.Scl.Rules.L false
                                                                                (↑(Params.q p) : ℝ))
                                                                              (Transcendence.Arith.Scl.Rules.L false
                                                                                (↑(Params.B p) : ℝ))
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p69)
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p70)
                                                                              (Transcendence.Arith.Scl.liftLe false
                                                                                (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                                                (Transcendence.Arith.Scl.Asym.natLe
                                                                                  (Params.q p) (Params.B p)
                                                                                  (Params.bounds p).1.2.1)
                                                                                (Transcendence.Arith.Scl.chainSW
                                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                                  (↑(1000000 : ℕ) : ℝ)
                                                                                  (↑(Params.q p) : ℝ)
                                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                                    (↑(1000000 : ℕ) : ℝ)
                                                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                                                      (Transcendence.Arith.Scl.Pack.envOf
                                                                                        _p23))
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p24)
                                                                                    (nat_lit 0)
                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                        (nat_lit 999999)
                                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                                                          (1 : ℝ)
                                                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                                                            (Transcendence.Arith.Scl.Pack.envOf
                                                                                              _p23))
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p25)
                                                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 1000000) (1 : ℝ))
                                                                                        (↑(1000000 : ℕ) : ℝ)
                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                          (1 : ℝ) (nat_lit 1000000)
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p25))
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p24)
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                          (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                                                          false (nat_lit 1000000)
                                                                                          (nat_lit 0)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                            (1000000 : ℕ)))))
                                                                                    (Eq.refl true))
                                                                                  (Transcendence.Arith.Scl.Asym.natLe
                                                                                    (1000000 : ℕ) (Params.q p)
                                                                                    (Params.bounds p).1.1))))))
                                                                        (Eq.refl true))))
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 4)
                                                                        (Transcendence.Arith.Scl.Rules.L false
                                                                          (↑(Params.B p) : ℝ)))
                                                                      (Transcendence.Arith.Scl.Rules.L false
                                                                        ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                        (Transcendence.Arith.Scl.Rules.L false
                                                                          (↑(Params.B p) : ℝ))
                                                                        (nat_lit 4)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p64))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p63)
                                                                      (Transcendence.Arith.Scl.Rules.npowLit false
                                                                              (↑(Params.B p) : ℝ) (4 : ℕ)
                                                                              (Eq.refl true)).2.2.1)))
                                                                (Eq.refl true))))
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 6517)
                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                              Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                (Transcendence.Arith.Scl.Pack.envOf _p50))
                                                              _p55 Transcendence.Arith.Scl.Rules.one_rule))))
                                                      (Eq.refl true))))))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                (Transcendence.Arith.Scl.Rules.L false
                                                  (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                                                (Transcendence.Arith.Scl.RealTerm.add
                                                  (Transcendence.Arith.Scl.Rules.L false
                                                    ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                                (Transcendence.Arith.Scl.Pack.atomM _p131)
                                                (Transcendence.Arith.Scl.Pack.addP
                                                  (Transcendence.Arith.Scl.Pack.atomP _p121)
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p125)))
                                                (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0)
                                                  (nat_lit 2) (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                  ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                                                  (Transcendence.Arith.Scl.Rules.exp_false
                                                      ((↑(Params.B p) : ℝ) ^ (4 : ℕ))).1
                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                    (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                      ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p159)
                                                    (Transcendence.Arith.Scl.Pack.scaleM ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                                                      (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p151))
                                                    (nat_lit 24)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                                ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p159)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p158)
                                                                (Transcendence.Arith.Scl.Asym.realNLe
                                                                  ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                                                  (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))) h)))
                                                            (Transcendence.Arith.Scl.Pack.mul
                                                              (nat_lit 30223145490365729338474164)
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                                  (Transcendence.Arith.Scl.Pack.envOf _p149))
                                                                _p167 Transcendence.Arith.Scl.Rules.one_rule)))
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 42367)
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70)
                                                                  (1 : ℝ))
                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                                  (nat_lit 100)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p163))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70) _p167)
                                                                Transcendence.Arith.Scl.Rules.log_two_false.2))
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p156)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p157)
                                                                (Transcendence.Arith.Scl.Rules.exp_false
                                                                    ((↑(Params.B p) : ℝ) ^ (4 : ℕ))).2))))
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                                ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                                                (Transcendence.Arith.Scl.RealTerm.add
                                                                  (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) (3 : ℝ))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p158)
                                                                (Transcendence.Arith.Scl.Pack.addP
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p155)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p154))
                                                                (Transcendence.Arith.Scl.Rules.add_rule
                                                                  (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) (3 : ℝ))))
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                                (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)
                                                                ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p155)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p153)
                                                                (Transcendence.Arith.Scl.Rules.nat_mul (3 : ℕ)
                                                                  (Params.m p ^ (2 : ℕ))))))
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ))
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ)))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p164)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p162)
                                                                (Transcendence.Arith.Scl.Rules.compareEq false
                                                                  (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)
                                                                  ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                                  (Transcendence.Arith.Scl.Rules.nat_mul (3 : ℕ)
                                                                    (Params.m p ^ (2 : ℕ))))))
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                                              (Transcendence.Arith.Scl.Pack.ofEq (3 : ℝ)
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                                                                  (1 : ℝ))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p154)
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p167)
                                                                (Transcendence.Arith.Scl.Rules.Scale.linear (3 : ℝ)
                                                                  (1 : ℝ) false (nat_lit 3) (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                    (nat_lit 3))))))))
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                                ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                                                                  (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p153)
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p152))
                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                  ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                                  (↑(Params.m p ^ (2 : ℕ)) : ℝ) false (nat_lit 3)
                                                                  (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.left
                                                                    (↑(3 : ℕ) : ℝ) (↑(Params.m p ^ (2 : ℕ)) : ℝ) false
                                                                    (nat_lit 3) (nat_lit 1)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                      (3 : ℕ))))))
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 74)
                                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                                (↑(Params.m p ^ (2 : ℕ)) : ℝ)
                                                                ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p152) _p168
                                                                (Transcendence.Arith.Scl.Rules.nat_pow (Params.m p)
                                                                  (2 : ℕ)))))
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p161)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p150)
                                                                (Transcendence.Arith.Scl.Rules.compareEq false
                                                                  (↑(Params.m p ^ (2 : ℕ)) : ℝ)
                                                                  ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                                                                  (Transcendence.Arith.Scl.Rules.nat_pow (Params.m p)
                                                                    (2 : ℕ)))))
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
                                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K false
                                                                    (nat_lit 3) (nat_lit 1)))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406)
                                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K false
                                                                    (nat_lit 3) (nat_lit 1))
                                                                  (nat_lit 256)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p160))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 406)
                                                                  _p169)
                                                                (Transcendence.Arith.Scl.Rules.Scale.enclose false
                                                                    (nat_lit 3) (nat_lit 256) (nat_lit 405)
                                                                    (nat_lit 406) (Eq.refl true) (Eq.refl true)).2))))
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ)))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p157)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p165)
                                                                (Transcendence.Arith.Scl.liftLt false
                                                                  (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                                  ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                                                  (Transcendence.Arith.Scl.Asym.realNLe
                                                                    ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                                                    (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))) h)
                                                                  (Transcendence.Arith.Scl.Rules.exp_false
                                                                      ((↑(Params.B p) : ℝ) ^ (4 : ℕ))).1)))
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                                                                  (Transcendence.Arith.Scl.Rules.L false
                                                                    ((↑(Params.m p) : ℝ) ^ (2 : ℕ))))
                                                                (Transcendence.Arith.Scl.RealTerm.add
                                                                  ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 1048576) (1 : ℝ)))
                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                  (Transcendence.Arith.Scl.Rules.L false
                                                                    ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
                                                                  (nat_lit 65536)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p150))
                                                                (Transcendence.Arith.Scl.Pack.addP _p168
                                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576)
                                                                    _p167))
                                                                ((Transcendence.Arith.Scl.Rules.log_rules false
                                                                        ((↑(Params.m p) : ℝ) ^ (2 : ℕ))).2.1
                                                                  (Transcendence.Arith.Scl.Rules.powEvenRules
                                                                      (↑(Params.m p) : ℝ) (2 : ℕ)
                                                                      (Transcendence.Arith.Scl.Rules.powEven
                                                                        (nat_lit 1))).1))))
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                                              (Transcendence.Arith.Scl.Pack.ofEq
                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                  ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ)))
                                                                (Transcendence.Arith.Scl.RealTerm.add
                                                                  (Transcendence.Arith.Scl.Rules.L false
                                                                    (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K false
                                                                    (nat_lit 3) (nat_lit 1)))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p162)
                                                                (Transcendence.Arith.Scl.Pack.addP
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p161)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p160))
                                                                ((Transcendence.Arith.Scl.Rules.Scale.lift false
                                                                      ((↑(3 : ℕ) : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                                                                      (↑(Params.m p ^ (2 : ℕ)) : ℝ) false (nat_lit 3)
                                                                      (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.left
                                                                        (↑(3 : ℕ) : ℝ) (↑(Params.m p ^ (2 : ℕ)) : ℝ)
                                                                        false (nat_lit 3) (nat_lit 1)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                          (3 : ℕ)))
                                                                      (Eq.refl true)).1
                                                                  (Transcendence.Arith.Scl.chainSW
                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                    ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                                                                    (↑(Params.m p ^ (2 : ℕ)) : ℝ)
                                                                    ((Transcendence.Arith.Scl.Rules.npowLit false
                                                                            (↑(Params.m p) : ℝ) (2 : ℕ)
                                                                            (Eq.refl true)).2.1
                                                                      (Transcendence.Arith.Scl.chainSW
                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                        (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                                        (↑(Params.m p) : ℝ)
                                                                        (Transcendence.Arith.Scl.chainSW
                                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                                          ((Transcendence.Arith.Scl.Rules.npowLit false
                                                                                  (↑(Params.B p) : ℝ) (500 : ℕ)
                                                                                  (Eq.refl true)).2.1
                                                                            (Transcendence.Arith.Scl.chainSW
                                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                                              (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                                              (Transcendence.Arith.Scl.chainSW
                                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                                  (↑(1000000 : ℕ) : ℝ)
                                                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                                                    (Transcendence.Arith.Scl.Pack.envOf
                                                                                      _p23))
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p24)
                                                                                  (nat_lit 0)
                                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                      (nat_lit 999999)
                                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                                        (1 : ℝ)
                                                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                                                          (Transcendence.Arith.Scl.Pack.envOf
                                                                                            _p23))
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p25)
                                                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                        (nat_lit 1000000) (1 : ℝ))
                                                                                      (↑(1000000 : ℕ) : ℝ)
                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                        (1 : ℝ) (nat_lit 1000000)
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p25))
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p24)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                        (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                                                        false (nat_lit 1000000)
                                                                                        (nat_lit 0)
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                          (1000000 : ℕ)))))
                                                                                  (Eq.refl true))
                                                                                (Transcendence.Arith.Scl.Asym.natLe
                                                                                  (1000000 : ℕ) (Params.q p)
                                                                                  (Params.bounds p).1.1))
                                                                              (Transcendence.Arith.Scl.Asym.natLe
                                                                                (Params.q p) (Params.B p)
                                                                                (Params.bounds p).1.2.1)))
                                                                          (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                            (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                                            (Transcendence.Arith.Scl.Rules.nat_pow
                                                                              (Params.B p) (500 : ℕ))))
                                                                        (Transcendence.Arith.Scl.Asym.natLe
                                                                          (Params.B p ^ (500 : ℕ)) (Params.m p)
                                                                          (Params.bounds p).1.2.2.1)))
                                                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                      (↑(Params.m p ^ (2 : ℕ)) : ℝ)
                                                                      ((↑(Params.m p) : ℝ) ^ (2 : ℕ))
                                                                      (Transcendence.Arith.Scl.Rules.nat_pow
                                                                        (Params.m p) (2 : ℕ)))))))
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 18446744073709551616) (1 : ℝ))
                                                                  ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 18446744073709551616)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p166))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p156)
                                                                  (Transcendence.Arith.Scl.RealTerm.notLe
                                                                    ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 18446744073709551616) (1 : ℝ))
                                                                    (Transcendence.Arith.Scl.revLe
                                                                      (Transcendence.Arith.Scl.RealTerm.le
                                                                        ((↑(Params.B p) : ℝ) ^ (4 : ℕ))
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 18446744073709551616) (1 : ℝ)))
                                                                      (Transcendence.Arith.Scl.Rules.L false
                                                                        ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                                      (Transcendence.Arith.Scl.RealTerm.add
                                                                        (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 64)
                                                                          (Transcendence.Arith.Scl.Rules.L false
                                                                            (2 : ℝ))))
                                                                      (Transcendence.Arith.Scl.Rules.compareLe false
                                                                        false false (nat_lit 0) (nat_lit 64)
                                                                        ((↑(Params.B p) : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                                        ((Transcendence.Arith.Scl.Rules.npowLit false
                                                                                (↑(Params.B p) : ℝ) (4 : ℕ)
                                                                                (Eq.refl true)).2.1
                                                                          (Transcendence.Arith.Scl.chainSW
                                                                            Transcendence.Arith.Scl.RealTerm.zero
                                                                            (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                                            (Transcendence.Arith.Scl.chainSW
                                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                                              (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                                (↑(1000000 : ℕ) : ℝ)
                                                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                                                  (Transcendence.Arith.Scl.Pack.envOf
                                                                                    _p23))
                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                  _p24)
                                                                                (nat_lit 0)
                                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                                  (Transcendence.Arith.Scl.Pack.mul
                                                                                    (nat_lit 999999)
                                                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                                                      (1 : ℝ)
                                                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                                                        (Transcendence.Arith.Scl.Pack.envOf
                                                                                          _p23))
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p25)
                                                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 1000000) (1 : ℝ))
                                                                                    (↑(1000000 : ℕ) : ℝ)
                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                      (1 : ℝ) (nat_lit 1000000)
                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                        _p25))
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p24)
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                      (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                                                                      (nat_lit 1000000) (nat_lit 0)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                        (1000000 : ℕ)))))
                                                                                (Eq.refl true))
                                                                              (Transcendence.Arith.Scl.Asym.natLe
                                                                                (1000000 : ℕ) (Params.q p)
                                                                                (Params.bounds p).1.1))
                                                                            (Transcendence.Arith.Scl.Asym.natLe
                                                                              (Params.q p) (Params.B p)
                                                                              (Params.bounds p).1.2.1))))
                                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                                        (Transcendence.Arith.Scl.RealTerm.add
                                                                          (Transcendence.Arith.Scl.Rules.L false
                                                                            (1 : ℝ))
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 64)
                                                                            (Transcendence.Arith.Scl.Rules.L false
                                                                              (2 : ℝ))))
                                                                        (Transcendence.Arith.Scl.Rules.L false
                                                                          ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                                        (Transcendence.Arith.Scl.Pack.addP
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p53)
                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                            (nat_lit 64)
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p52)))
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p51)
                                                                        (nat_lit 639)
                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                              (nat_lit 639)
                                                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                                                (Transcendence.Arith.Scl.Rules.L false
                                                                                  (1 : ℝ))
                                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                  _p53)
                                                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                                                  (Transcendence.Arith.Scl.Pack.envOf
                                                                                    _p50))
                                                                                (Transcendence.Arith.Scl.RealTerm.eqLe
                                                                                  (Transcendence.Arith.Scl.Rules.L false
                                                                                    (1 : ℝ))
                                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                                  (Transcendence.Arith.Scl.Rules.log_one_rule
                                                                                    false))))
                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                              (nat_lit 4095)
                                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 10)
                                                                                  (Transcendence.Arith.Scl.Rules.L false
                                                                                    (2 : ℝ)))
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 7) (1 : ℝ))
                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                  (Transcendence.Arith.Scl.Rules.L false
                                                                                    (2 : ℝ))
                                                                                  (nat_lit 10)
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p52))
                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                  (nat_lit 7) _p55)
                                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 10)
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      false (2 : ℝ)))
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 7) (1 : ℝ))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                    (nat_lit 10)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p58))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (1 : ℝ) (nat_lit 7)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p59))
                                                                                  (nat_lit 9)
                                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 100)
                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                        false (2 : ℝ)))
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 70) (1 : ℝ))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                        false (2 : ℝ))
                                                                                      (nat_lit 100)
                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                        _p58))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                      (nat_lit 70)
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p59))
                                                                                    Transcendence.Arith.Scl.Rules.log_two_false.2)
                                                                                  (Eq.refl true)))))
                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                              (nat_lit 9)
                                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 3519) (1 : ℝ))
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 64)
                                                                                  (Transcendence.Arith.Scl.Rules.L false
                                                                                    ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                  (1 : ℝ) (nat_lit 3519)
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p54))
                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                  (nat_lit 64)
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p51))
                                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 3519) (1 : ℝ))
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 64)
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      false
                                                                                      ((↑(Params.B p) : ℝ) ^ (4 : ℕ))))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                    (nat_lit 3519)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p65))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      false
                                                                                      ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                                                    (nat_lit 64)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p63))
                                                                                  (nat_lit 3)
                                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                      (nat_lit 3)
                                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 3519) (1 : ℝ))
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 256)
                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                            false (↑(Params.B p) : ℝ)))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                          (1 : ℝ) (nat_lit 3519)
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p65))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                          (nat_lit 256)
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p64))
                                                                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 3519) (1 : ℝ))
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 256)
                                                                                            (Transcendence.Arith.Scl.Rules.L
                                                                                              false
                                                                                              (↑(Params.B p) : ℝ)))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                                            (nat_lit 3519)
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p71))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                            (Transcendence.Arith.Scl.Rules.L
                                                                                              false (↑(Params.B p) : ℝ))
                                                                                            (nat_lit 256)
                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                              _p70))
                                                                                          (nat_lit 0)
                                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 3519) (1 : ℝ))
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 256)
                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                  false
                                                                                                  (↑(Params.q p) : ℝ)))
                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                (1 : ℝ) (nat_lit 3519)
                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                  _p71))
                                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                (nat_lit 256)
                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                  _p69))
                                                                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 3519)
                                                                                                  (1 : ℝ))
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 256)
                                                                                                  (Transcendence.Arith.Scl.Rules.L
                                                                                                    false
                                                                                                    (↑(Params.q p) :
                                                                                                      ℝ)))
                                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                  (nat_lit 3519)
                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                    _p76))
                                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                  (Transcendence.Arith.Scl.Rules.L
                                                                                                    false
                                                                                                    (↑(Params.q p) : ℝ))
                                                                                                  (nat_lit 256)
                                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                                    _p74))
                                                                                                (nat_lit 0)
                                                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 3519)
                                                                                                      (1 : ℝ))
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 256)
                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                        false
                                                                                                        (↑(1000000 :
                                                                                                              ℕ) :
                                                                                                          ℝ)))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                      (1 : ℝ)
                                                                                                      (nat_lit 3519)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                        _p76))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                      (nat_lit 256)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                        _p75))
                                                                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                        (nat_lit 3519)
                                                                                                        (1 : ℝ))
                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                        (nat_lit 256)
                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                          false
                                                                                                          (↑(1000000 :
                                                                                                                ℕ) :
                                                                                                            ℝ)))
                                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                        (nat_lit 3519)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                          _p81))
                                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                          false
                                                                                                          (↑(1000000 :
                                                                                                                ℕ) :
                                                                                                            ℝ))
                                                                                                        (nat_lit 256)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                          _p79))
                                                                                                      (nat_lit 0)
                                                                                                      (Transcendence.Arith.Scl.Pack.sum
                                                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                            (nat_lit
                                                                                                              3519)
                                                                                                            (1 : ℝ))
                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                            (nat_lit
                                                                                                              256)
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                              false
                                                                                                              (nat_lit
                                                                                                                1000000)
                                                                                                              (nat_lit
                                                                                                                1)))
                                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                            (1 : ℝ)
                                                                                                            (nat_lit
                                                                                                              3519)
                                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                                              _p81))
                                                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                            (nat_lit
                                                                                                              256)
                                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                                              _p80))
                                                                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                              (nat_lit
                                                                                                                3519)
                                                                                                              (1 : ℝ))
                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                              (nat_lit
                                                                                                                256)
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                false
                                                                                                                (nat_lit
                                                                                                                  1000000)
                                                                                                                (nat_lit
                                                                                                                  1)))
                                                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                              (nat_lit
                                                                                                                3519)
                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                _p89))
                                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                false
                                                                                                                (nat_lit
                                                                                                                  1000000)
                                                                                                                (nat_lit
                                                                                                                  1))
                                                                                                              (nat_lit
                                                                                                                256)
                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                _p88))
                                                                                                            (nat_lit
                                                                                                              2499)
                                                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                                (nat_lit
                                                                                                                  38399)
                                                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                    (nat_lit
                                                                                                                      69)
                                                                                                                    (1 :
                                                                                                                      ℝ))
                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                    (nat_lit
                                                                                                                      100)
                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                      false
                                                                                                                      (nat_lit
                                                                                                                        2)
                                                                                                                      (nat_lit
                                                                                                                        1)))
                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                    (1 :
                                                                                                                      ℝ)
                                                                                                                    (nat_lit
                                                                                                                      69)
                                                                                                                    _p90)
                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                    (nat_lit
                                                                                                                      100)
                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                      _p87))
                                                                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                      (nat_lit
                                                                                                                        69)
                                                                                                                      (1 :
                                                                                                                        ℝ))
                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                      (nat_lit
                                                                                                                        100)
                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                        false
                                                                                                                        (nat_lit
                                                                                                                          2)
                                                                                                                        (nat_lit
                                                                                                                          1)))
                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                      (nat_lit
                                                                                                                        69)
                                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                        _p96))
                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                        false
                                                                                                                        (nat_lit
                                                                                                                          2)
                                                                                                                        (nat_lit
                                                                                                                          1))
                                                                                                                      (nat_lit
                                                                                                                        100)
                                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                        _p94))
                                                                                                                    (nat_lit
                                                                                                                      0)
                                                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                          (nat_lit
                                                                                                                            69)
                                                                                                                          (1 :
                                                                                                                            ℝ))
                                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                          (nat_lit
                                                                                                                            100)
                                                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                                                            false
                                                                                                                            (2 :
                                                                                                                              ℝ)))
                                                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                          (1 :
                                                                                                                            ℝ)
                                                                                                                          (nat_lit
                                                                                                                            69)
                                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                            _p96))
                                                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                          (nat_lit
                                                                                                                            100)
                                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                            _p95))
                                                                                                                        Transcendence.Arith.Scl.Rules.log_two_false.1)
                                                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                                                        (nat_lit
                                                                                                                          99)
                                                                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                                                            false
                                                                                                                            (2 :
                                                                                                                              ℝ))
                                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                            false
                                                                                                                            (nat_lit
                                                                                                                              2)
                                                                                                                            (nat_lit
                                                                                                                              1))
                                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                            _p95)
                                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                            _p94)
                                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K2
                                                                                                                            false))))
                                                                                                                    (Eq.refl
                                                                                                                      true))))
                                                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                                                  (nat_lit
                                                                                                                    99)
                                                                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                      (nat_lit
                                                                                                                        61479)
                                                                                                                      (1 :
                                                                                                                        ℝ))
                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                      (nat_lit
                                                                                                                        6400)
                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                        false
                                                                                                                        (nat_lit
                                                                                                                          15625)
                                                                                                                        (nat_lit
                                                                                                                          1)))
                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                      (1 :
                                                                                                                        ℝ)
                                                                                                                      (nat_lit
                                                                                                                        61479)
                                                                                                                      _p90)
                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                      (nat_lit
                                                                                                                        6400)
                                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                        _p86))
                                                                                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                        (nat_lit
                                                                                                                          61479)
                                                                                                                        (1 :
                                                                                                                          ℝ))
                                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                        (nat_lit
                                                                                                                          6400)
                                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                          false
                                                                                                                          (nat_lit
                                                                                                                            15625)
                                                                                                                          (nat_lit
                                                                                                                            1)))
                                                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                        (nat_lit
                                                                                                                          61479)
                                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                          _p102))
                                                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                          false
                                                                                                                          (nat_lit
                                                                                                                            15625)
                                                                                                                          (nat_lit
                                                                                                                            1))
                                                                                                                        (nat_lit
                                                                                                                          6400)
                                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                          _p101))
                                                                                                                      (nat_lit
                                                                                                                        1)
                                                                                                                      (Transcendence.Arith.Scl.Pack.sum
                                                                                                                        (Transcendence.Arith.Scl.Pack.mul
                                                                                                                          (nat_lit
                                                                                                                            5)
                                                                                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                              (nat_lit
                                                                                                                                20493)
                                                                                                                              (1 :
                                                                                                                                ℝ))
                                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                              (nat_lit
                                                                                                                                12800)
                                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                false
                                                                                                                                (nat_lit
                                                                                                                                  5)
                                                                                                                                (nat_lit
                                                                                                                                  1)))
                                                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                              (1 :
                                                                                                                                ℝ)
                                                                                                                              (nat_lit
                                                                                                                                20493)
                                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                _p102))
                                                                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                              (nat_lit
                                                                                                                                12800)
                                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                _p100))
                                                                                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                (nat_lit
                                                                                                                                  20493)
                                                                                                                                (1 :
                                                                                                                                  ℝ))
                                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                (nat_lit
                                                                                                                                  12800)
                                                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                  false
                                                                                                                                  (nat_lit
                                                                                                                                    5)
                                                                                                                                  (nat_lit
                                                                                                                                    1)))
                                                                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                (nat_lit
                                                                                                                                  20493)
                                                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                  _p108))
                                                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                  false
                                                                                                                                  (nat_lit
                                                                                                                                    5)
                                                                                                                                  (nat_lit
                                                                                                                                    1))
                                                                                                                                (nat_lit
                                                                                                                                  12800)
                                                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                  _p106))
                                                                                                                              (nat_lit
                                                                                                                                1)
                                                                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                  (nat_lit
                                                                                                                                    593)
                                                                                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                      (nat_lit
                                                                                                                                        69)
                                                                                                                                      (1 :
                                                                                                                                        ℝ))
                                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                      (nat_lit
                                                                                                                                        100)
                                                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                                                        false
                                                                                                                                        (2 :
                                                                                                                                          ℝ)))
                                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                      (1 :
                                                                                                                                        ℝ)
                                                                                                                                      (nat_lit
                                                                                                                                        69)
                                                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                        _p108))
                                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                      (nat_lit
                                                                                                                                        100)
                                                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                        _p107))
                                                                                                                                    Transcendence.Arith.Scl.Rules.log_two_false.1))
                                                                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                  (nat_lit
                                                                                                                                    99)
                                                                                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                      (nat_lit
                                                                                                                                        594)
                                                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                                                        false
                                                                                                                                        (2 :
                                                                                                                                          ℝ)))
                                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                      (nat_lit
                                                                                                                                        256)
                                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                        false
                                                                                                                                        (nat_lit
                                                                                                                                          5)
                                                                                                                                        (nat_lit
                                                                                                                                          1)))
                                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                                                        false
                                                                                                                                        (2 :
                                                                                                                                          ℝ))
                                                                                                                                      (nat_lit
                                                                                                                                        594)
                                                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                        _p107))
                                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                      (nat_lit
                                                                                                                                        256)
                                                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                        _p106))
                                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                                                                        false
                                                                                                                                        (nat_lit
                                                                                                                                          5)
                                                                                                                                        (nat_lit
                                                                                                                                          256)
                                                                                                                                        (nat_lit
                                                                                                                                          594)
                                                                                                                                        (nat_lit
                                                                                                                                          595)
                                                                                                                                        (Eq.refl
                                                                                                                                          true)
                                                                                                                                        (Eq.refl
                                                                                                                                          true)).1)))
                                                                                                                              (Eq.refl
                                                                                                                                true))))
                                                                                                                        (Transcendence.Arith.Scl.Pack.mul
                                                                                                                          (nat_lit
                                                                                                                            12799)
                                                                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                              (nat_lit
                                                                                                                                6)
                                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                false
                                                                                                                                (nat_lit
                                                                                                                                  5)
                                                                                                                                (nat_lit
                                                                                                                                  1)))
                                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                              false
                                                                                                                              (nat_lit
                                                                                                                                15625)
                                                                                                                              (nat_lit
                                                                                                                                1))
                                                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                false
                                                                                                                                (nat_lit
                                                                                                                                  5)
                                                                                                                                (nat_lit
                                                                                                                                  1))
                                                                                                                              (nat_lit
                                                                                                                                6)
                                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                _p100))
                                                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                              _p101)
                                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.Kpower
                                                                                                                              false
                                                                                                                              (nat_lit
                                                                                                                                15625)
                                                                                                                              (nat_lit
                                                                                                                                6)
                                                                                                                              (nat_lit
                                                                                                                                5)
                                                                                                                              (Eq.refl
                                                                                                                                true)))))
                                                                                                                      (Eq.refl
                                                                                                                        true))))
                                                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                                                  (nat_lit
                                                                                                                    639999)
                                                                                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                                    (Transcendence.Arith.Scl.RealTerm.add
                                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                        (nat_lit
                                                                                                                          6)
                                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                          false
                                                                                                                          (nat_lit
                                                                                                                            2)
                                                                                                                          (nat_lit
                                                                                                                            1)))
                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                        false
                                                                                                                        (nat_lit
                                                                                                                          15625)
                                                                                                                        (nat_lit
                                                                                                                          1)))
                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                      false
                                                                                                                      (nat_lit
                                                                                                                        1000000)
                                                                                                                      (nat_lit
                                                                                                                        1))
                                                                                                                    (Transcendence.Arith.Scl.Pack.addM
                                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                        (nat_lit
                                                                                                                          6)
                                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                          false
                                                                                                                          (nat_lit
                                                                                                                            2)
                                                                                                                          (nat_lit
                                                                                                                            1)))
                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                        false
                                                                                                                        (nat_lit
                                                                                                                          15625)
                                                                                                                        (nat_lit
                                                                                                                          1))
                                                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                          false
                                                                                                                          (nat_lit
                                                                                                                            2)
                                                                                                                          (nat_lit
                                                                                                                            1))
                                                                                                                        (nat_lit
                                                                                                                          6)
                                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                          _p87))
                                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                        _p86))
                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                      _p88)
                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.Kproduct
                                                                                                                      false
                                                                                                                      (nat_lit
                                                                                                                        1000000)
                                                                                                                      (nat_lit
                                                                                                                        6)
                                                                                                                      (nat_lit
                                                                                                                        2)
                                                                                                                      (nat_lit
                                                                                                                        15625)
                                                                                                                      (Eq.refl
                                                                                                                        true)
                                                                                                                      (Eq.refl
                                                                                                                        true))))))
                                                                                                            (Eq.refl
                                                                                                              true)))
                                                                                                        (Transcendence.Arith.Scl.Pack.mul
                                                                                                          (nat_lit 255)
                                                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                              false
                                                                                                              (nat_lit
                                                                                                                1000000)
                                                                                                              (nat_lit
                                                                                                                1))
                                                                                                            (Transcendence.Arith.Scl.Rules.L
                                                                                                              false
                                                                                                              (↑(1000000 :
                                                                                                                    ℕ) :
                                                                                                                ℝ))
                                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                                              _p80)
                                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                                              _p79)
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.liftUnit
                                                                                                              false
                                                                                                              (↑(1000000 :
                                                                                                                    ℕ) :
                                                                                                                ℝ)
                                                                                                              false
                                                                                                              (nat_lit
                                                                                                                1000000)
                                                                                                              (nat_lit
                                                                                                                1)
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                                (1000000 :
                                                                                                                  ℕ))))))
                                                                                                      (Eq.refl true)))
                                                                                                  (Transcendence.Arith.Scl.Pack.mul
                                                                                                    (nat_lit 255)
                                                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                        false
                                                                                                        (↑(1000000 :
                                                                                                              ℕ) :
                                                                                                          ℝ))
                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                        false
                                                                                                        (↑(Params.q p) :
                                                                                                          ℝ))
                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                        _p75)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                        _p74)
                                                                                                      (Transcendence.Arith.Scl.liftLe
                                                                                                        false
                                                                                                        (↑(1000000 :
                                                                                                              ℕ) :
                                                                                                          ℝ)
                                                                                                        (↑(Params.q p) :
                                                                                                          ℝ)
                                                                                                        (Transcendence.Arith.Scl.Asym.natLe
                                                                                                          (1000000 : ℕ)
                                                                                                          (Params.q p)
                                                                                                          (Params.bounds
                                                                                                                p).1.1)
                                                                                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                                                                          (↑(1000000 :
                                                                                                                ℕ) :
                                                                                                            ℝ)
                                                                                                          (Transcendence.Arith.Scl.Pack.zeroP
                                                                                                            (Transcendence.Arith.Scl.Pack.envOf
                                                                                                              _p23))
                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                            _p24)
                                                                                                          (nat_lit 0)
                                                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                                                              (nat_lit
                                                                                                                999999)
                                                                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                                                                (1 : ℝ)
                                                                                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                                                                                  (Transcendence.Arith.Scl.Pack.envOf
                                                                                                                    _p23))
                                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                  _p25)
                                                                                                                Transcendence.Arith.Scl.Rules.one_rule))
                                                                                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                (nat_lit
                                                                                                                  1000000)
                                                                                                                (1 : ℝ))
                                                                                                              (↑(1000000 :
                                                                                                                    ℕ) :
                                                                                                                ℝ)
                                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                (1 : ℝ)
                                                                                                                (nat_lit
                                                                                                                  1000000)
                                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                  _p25))
                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                _p24)
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                                (↑(1000000 :
                                                                                                                      ℕ) :
                                                                                                                  ℝ)
                                                                                                                (1 : ℝ)
                                                                                                                false
                                                                                                                (nat_lit
                                                                                                                  1000000)
                                                                                                                (nat_lit
                                                                                                                  0)
                                                                                                                (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                                  (1000000 :
                                                                                                                    ℕ)))))
                                                                                                          (Eq.refl
                                                                                                            true))))))
                                                                                                (Eq.refl true)))
                                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                                              (nat_lit 255)
                                                                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                  false
                                                                                                  (↑(Params.q p) : ℝ))
                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                  false
                                                                                                  (↑(Params.B p) : ℝ))
                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                  _p69)
                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                  _p70)
                                                                                                (Transcendence.Arith.Scl.liftLe
                                                                                                  false
                                                                                                  (↑(Params.q p) : ℝ)
                                                                                                  (↑(Params.B p) : ℝ)
                                                                                                  (Transcendence.Arith.Scl.Asym.natLe
                                                                                                    (Params.q p)
                                                                                                    (Params.B p)
                                                                                                    (Params.bounds
                                                                                                            p).1.2.1)
                                                                                                  (Transcendence.Arith.Scl.chainSW
                                                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                                                    (↑(1000000 : ℕ) : ℝ)
                                                                                                    (↑(Params.q p) : ℝ)
                                                                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                                                                      (↑(1000000 : ℕ) :
                                                                                                        ℝ)
                                                                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                                                                        (Transcendence.Arith.Scl.Pack.envOf
                                                                                                          _p23))
                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                        _p24)
                                                                                                      (nat_lit 0)
                                                                                                      (Transcendence.Arith.Scl.Pack.sum
                                                                                                        (Transcendence.Arith.Scl.Pack.mul
                                                                                                          (nat_lit
                                                                                                            999999)
                                                                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                            Transcendence.Arith.Scl.RealTerm.zero
                                                                                                            (1 : ℝ)
                                                                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                                                                              (Transcendence.Arith.Scl.Pack.envOf
                                                                                                                _p23))
                                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                                              _p25)
                                                                                                            Transcendence.Arith.Scl.Rules.one_rule))
                                                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                            (nat_lit
                                                                                                              1000000)
                                                                                                            (1 : ℝ))
                                                                                                          (↑(1000000 :
                                                                                                                ℕ) :
                                                                                                            ℝ)
                                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                            (1 : ℝ)
                                                                                                            (nat_lit
                                                                                                              1000000)
                                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                                              _p25))
                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                            _p24)
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                            (↑(1000000 :
                                                                                                                  ℕ) :
                                                                                                              ℝ)
                                                                                                            (1 : ℝ)
                                                                                                            false
                                                                                                            (nat_lit
                                                                                                              1000000)
                                                                                                            (nat_lit 0)
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                              (1000000 :
                                                                                                                ℕ)))))
                                                                                                      (Eq.refl true))
                                                                                                    (Transcendence.Arith.Scl.Asym.natLe
                                                                                                      (1000000 : ℕ)
                                                                                                      (Params.q p)
                                                                                                      (Params.bounds
                                                                                                            p).1.1))))))
                                                                                          (Eq.refl true))))
                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                      (nat_lit 255)
                                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 4)
                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                            false (↑(Params.B p) : ℝ)))
                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                          false
                                                                                          ((↑(Params.B p) : ℝ) ^
                                                                                            (4 : ℕ)))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                            false (↑(Params.B p) : ℝ))
                                                                                          (nat_lit 4)
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p64))
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p63)
                                                                                        (Transcendence.Arith.Scl.Rules.npowLit
                                                                                                false
                                                                                                (↑(Params.B p) : ℝ)
                                                                                                (4 : ℕ)
                                                                                                (Eq.refl true)).2.2.1)))
                                                                                  (Eq.refl true))))
                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                              (nat_lit 6517)
                                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                                (1 : ℝ)
                                                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                                                  (Transcendence.Arith.Scl.Pack.envOf
                                                                                    _p50))
                                                                                _p55
                                                                                Transcendence.Arith.Scl.Rules.one_rule))))
                                                                        (Eq.refl true))))))
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                  (Transcendence.Arith.Scl.Rules.L false
                                                                    ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ)))
                                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                                    (Transcendence.Arith.Scl.Rules.L false
                                                                      (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ))
                                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p165)
                                                                  (Transcendence.Arith.Scl.Pack.addP
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p164)
                                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1)
                                                                      _p169))
                                                                  (Transcendence.Arith.Scl.Rules.compareLe false false
                                                                    false (nat_lit 0) (nat_lit 1)
                                                                    ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) + (3 : ℝ))
                                                                    (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)
                                                                    (Transcendence.Arith.Scl.chainWS
                                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                                      (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                                      ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) +
                                                                        (3 : ℝ))
                                                                      (Transcendence.Arith.Scl.RealTerm.weaken
                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                        (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ)))
                                                                        (Transcendence.Arith.Scl.Rules.exp_false
                                                                            ((↑(Params.B p) : ℝ) ^ (4 : ℕ))).1)
                                                                      (Transcendence.Arith.Scl.Asym.realNLe
                                                                        ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) +
                                                                          (3 : ℝ))
                                                                        (Real.exp ((↑(Params.B p) : ℝ) ^ (4 : ℕ))) h))
                                                                    (Transcendence.Arith.Scl.Pack.concludeLE
                                                                      ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) +
                                                                        (3 : ℝ))
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 2)
                                                                        (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p173)
                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                        (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)
                                                                        (nat_lit 2)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p175))
                                                                      (nat_lit 0)
                                                                      (Transcendence.Arith.Scl.Pack.sum
                                                                        (Transcendence.Arith.Scl.Pack.ofEq
                                                                          ((↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ) +
                                                                            (3 : ℝ))
                                                                          (Transcendence.Arith.Scl.RealTerm.add
                                                                            (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)
                                                                            (3 : ℝ))
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p173)
                                                                          (Transcendence.Arith.Scl.Pack.addP _p176
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p174))
                                                                          (Transcendence.Arith.Scl.Rules.add_rule
                                                                            (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)
                                                                            (3 : ℝ)))
                                                                        (Transcendence.Arith.Scl.Pack.ofLE (3 : ℝ)
                                                                          (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p174)
                                                                          _p176
                                                                          (Transcendence.Arith.Scl.Pack.concludeLE
                                                                            (3 : ℝ)
                                                                            (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) : ℝ)
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p180)
                                                                            (Transcendence.Arith.Scl.Pack.atomM _p181)
                                                                            (nat_lit 0)
                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                              (Transcendence.Arith.Scl.Pack.ofLE (3 : ℝ)
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 3) (1 : ℝ))
                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                  _p180)
                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                  (nat_lit 3) _p183)
                                                                                (Transcendence.Arith.Scl.RealTerm.eqLe
                                                                                  (3 : ℝ)
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 3) (1 : ℝ))
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                    (3 : ℝ) (1 : ℝ) false (nat_lit 3)
                                                                                    (nat_lit 0)
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                      (nat_lit 3)))))
                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 167435567101) (1 : ℝ))
                                                                                  (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) :
                                                                                    ℝ)
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (1 : ℝ) (nat_lit 167435567101)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p182))
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p181)
                                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 167435567101) (1 : ℝ))
                                                                                    (↑((3 : ℕ) * Params.m p ^ (2 : ℕ)) :
                                                                                      ℝ)
                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                      (nat_lit 167435567101) _p192)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p190)
                                                                                    (nat_lit 0)
                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                                                        (3 : ℝ)
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 3) (1 : ℝ))
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p189)
                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                          (nat_lit 3) _p192)
                                                                                        (Transcendence.Arith.Scl.RealTerm.eqLe
                                                                                          (3 : ℝ)
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 3) (1 : ℝ))
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                            (3 : ℝ) (1 : ℝ) false
                                                                                            (nat_lit 3) (nat_lit 0)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                              (nat_lit 3)))))
                                                                                      (Transcendence.Arith.Scl.Pack.sum
                                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 167435567104)
                                                                                            (1 : ℝ))
                                                                                          ((↑((3 : ℕ) *
                                                                                                  Params.m p ^
                                                                                                    (2 : ℕ)) :
                                                                                              ℝ) +
                                                                                            (3 : ℝ))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                            (1 : ℝ)
                                                                                            (nat_lit 167435567104)
                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                              _p191))
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p188)
                                                                                          (Transcendence.Arith.Scl.chainSW
                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                              (nat_lit 167435567104)
                                                                                              (1 : ℝ))
                                                                                            (Real.exp
                                                                                              ((↑(Params.B p) : ℝ) ^
                                                                                                (4 : ℕ)))
                                                                                            ((↑((3 : ℕ) *
                                                                                                    Params.m p ^
                                                                                                      (2 : ℕ)) :
                                                                                                ℝ) +
                                                                                              (3 : ℝ))
                                                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 167435567104)
                                                                                                (1 : ℝ))
                                                                                              (Real.exp
                                                                                                ((↑(Params.B p) : ℝ) ^
                                                                                                  (4 : ℕ)))
                                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                (nat_lit 167435567104)
                                                                                                _p199)
                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                _p196)
                                                                                              (nat_lit 0)
                                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                                  (nat_lit 65535)
                                                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 2554880)
                                                                                                      (1 : ℝ))
                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                      false
                                                                                                      (Real.exp
                                                                                                        ((↑(Params.B
                                                                                                                p) :
                                                                                                            ℝ) ^
                                                                                                          (4 : ℕ))))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                      (1 : ℝ)
                                                                                                      (nat_lit 2554880)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                        _p198))
                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                      _p197)
                                                                                                    (Transcendence.Arith.Scl.chainSW
                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                        (nat_lit
                                                                                                          2554880)
                                                                                                        (1 : ℝ))
                                                                                                      ((↑(Params.B p) :
                                                                                                          ℝ) ^
                                                                                                        (4 : ℕ))
                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                        false
                                                                                                        (Real.exp
                                                                                                          ((↑(Params.B
                                                                                                                  p) :
                                                                                                              ℝ) ^
                                                                                                            (4 : ℕ))))
                                                                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                          (nat_lit
                                                                                                            2554880)
                                                                                                          (1 : ℝ))
                                                                                                        ((↑(Params.B
                                                                                                                p) :
                                                                                                            ℝ) ^
                                                                                                          (4 : ℕ))
                                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                          (nat_lit
                                                                                                            2554880)
                                                                                                          _p206)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                          _p204)
                                                                                                        (nat_lit 63)
                                                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                                            (nat_lit
                                                                                                              65535)
                                                                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                (nat_lit
                                                                                                                  3519)
                                                                                                                (1 : ℝ))
                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                (nat_lit
                                                                                                                  64)
                                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                                  false
                                                                                                                  ((↑(Params.B
                                                                                                                          p) :
                                                                                                                      ℝ) ^
                                                                                                                    (4 :
                                                                                                                      ℕ))))
                                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                (1 : ℝ)
                                                                                                                (nat_lit
                                                                                                                  3519)
                                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                  _p205))
                                                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                (nat_lit
                                                                                                                  64)
                                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                  _p203))
                                                                                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                  (nat_lit
                                                                                                                    3519)
                                                                                                                  (1 :
                                                                                                                    ℝ))
                                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                  (nat_lit
                                                                                                                    64)
                                                                                                                  (Transcendence.Arith.Scl.Rules.L
                                                                                                                    false
                                                                                                                    ((↑(Params.B
                                                                                                                            p) :
                                                                                                                        ℝ) ^
                                                                                                                      (4 :
                                                                                                                        ℕ))))
                                                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                  (nat_lit
                                                                                                                    3519)
                                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                    _p65))
                                                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                  (Transcendence.Arith.Scl.Rules.L
                                                                                                                    false
                                                                                                                    ((↑(Params.B
                                                                                                                            p) :
                                                                                                                        ℝ) ^
                                                                                                                      (4 :
                                                                                                                        ℕ)))
                                                                                                                  (nat_lit
                                                                                                                    64)
                                                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                    _p63))
                                                                                                                (nat_lit
                                                                                                                  3)
                                                                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                                                                  (Transcendence.Arith.Scl.Pack.mul
                                                                                                                    (nat_lit
                                                                                                                      3)
                                                                                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                        (nat_lit
                                                                                                                          3519)
                                                                                                                        (1 :
                                                                                                                          ℝ))
                                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                        (nat_lit
                                                                                                                          256)
                                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                                          false
                                                                                                                          (↑(Params.B
                                                                                                                                p) :
                                                                                                                            ℝ)))
                                                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                        (1 :
                                                                                                                          ℝ)
                                                                                                                        (nat_lit
                                                                                                                          3519)
                                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                          _p65))
                                                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                        (nat_lit
                                                                                                                          256)
                                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                          _p64))
                                                                                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                          (nat_lit
                                                                                                                            3519)
                                                                                                                          (1 :
                                                                                                                            ℝ))
                                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                          (nat_lit
                                                                                                                            256)
                                                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                                                            false
                                                                                                                            (↑(Params.B
                                                                                                                                  p) :
                                                                                                                              ℝ)))
                                                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                          (nat_lit
                                                                                                                            3519)
                                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                            _p71))
                                                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                                                            false
                                                                                                                            (↑(Params.B
                                                                                                                                  p) :
                                                                                                                              ℝ))
                                                                                                                          (nat_lit
                                                                                                                            256)
                                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                            _p70))
                                                                                                                        (nat_lit
                                                                                                                          0)
                                                                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                              (nat_lit
                                                                                                                                3519)
                                                                                                                              (1 :
                                                                                                                                ℝ))
                                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                              (nat_lit
                                                                                                                                256)
                                                                                                                              (Transcendence.Arith.Scl.Rules.L
                                                                                                                                false
                                                                                                                                (↑(Params.q
                                                                                                                                      p) :
                                                                                                                                  ℝ)))
                                                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                              (1 :
                                                                                                                                ℝ)
                                                                                                                              (nat_lit
                                                                                                                                3519)
                                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                _p71))
                                                                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                              (nat_lit
                                                                                                                                256)
                                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                _p69))
                                                                                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                (nat_lit
                                                                                                                                  3519)
                                                                                                                                (1 :
                                                                                                                                  ℝ))
                                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                (nat_lit
                                                                                                                                  256)
                                                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                                                  false
                                                                                                                                  (↑(Params.q
                                                                                                                                        p) :
                                                                                                                                    ℝ)))
                                                                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                (nat_lit
                                                                                                                                  3519)
                                                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                  _p76))
                                                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                                                  false
                                                                                                                                  (↑(Params.q
                                                                                                                                        p) :
                                                                                                                                    ℝ))
                                                                                                                                (nat_lit
                                                                                                                                  256)
                                                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                  _p74))
                                                                                                                              (nat_lit
                                                                                                                                0)
                                                                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                    (nat_lit
                                                                                                                                      3519)
                                                                                                                                    (1 :
                                                                                                                                      ℝ))
                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                    (nat_lit
                                                                                                                                      256)
                                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                                      false
                                                                                                                                      (↑(1000000 :
                                                                                                                                            ℕ) :
                                                                                                                                        ℝ)))
                                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                    (1 :
                                                                                                                                      ℝ)
                                                                                                                                    (nat_lit
                                                                                                                                      3519)
                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                      _p76))
                                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                    (nat_lit
                                                                                                                                      256)
                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                      _p75))
                                                                                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                      (nat_lit
                                                                                                                                        3519)
                                                                                                                                      (1 :
                                                                                                                                        ℝ))
                                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                      (nat_lit
                                                                                                                                        256)
                                                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                                                        false
                                                                                                                                        (↑(1000000 :
                                                                                                                                              ℕ) :
                                                                                                                                          ℝ)))
                                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                      (nat_lit
                                                                                                                                        3519)
                                                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                        _p81))
                                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                                                        false
                                                                                                                                        (↑(1000000 :
                                                                                                                                              ℕ) :
                                                                                                                                          ℝ))
                                                                                                                                      (nat_lit
                                                                                                                                        256)
                                                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                        _p79))
                                                                                                                                    (nat_lit
                                                                                                                                      0)
                                                                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                          (nat_lit
                                                                                                                                            3519)
                                                                                                                                          (1 :
                                                                                                                                            ℝ))
                                                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                          (nat_lit
                                                                                                                                            256)
                                                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                            false
                                                                                                                                            (nat_lit
                                                                                                                                              1000000)
                                                                                                                                            (nat_lit
                                                                                                                                              1)))
                                                                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                          (1 :
                                                                                                                                            ℝ)
                                                                                                                                          (nat_lit
                                                                                                                                            3519)
                                                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                            _p81))
                                                                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                          (nat_lit
                                                                                                                                            256)
                                                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                            _p80))
                                                                                                                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                            (nat_lit
                                                                                                                                              3519)
                                                                                                                                            (1 :
                                                                                                                                              ℝ))
                                                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                            (nat_lit
                                                                                                                                              256)
                                                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                              false
                                                                                                                                              (nat_lit
                                                                                                                                                1000000)
                                                                                                                                              (nat_lit
                                                                                                                                                1)))
                                                                                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                            (nat_lit
                                                                                                                                              3519)
                                                                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                              _p89))
                                                                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                              false
                                                                                                                                              (nat_lit
                                                                                                                                                1000000)
                                                                                                                                              (nat_lit
                                                                                                                                                1))
                                                                                                                                            (nat_lit
                                                                                                                                              256)
                                                                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                              _p88))
                                                                                                                                          (nat_lit
                                                                                                                                            2499)
                                                                                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                              (nat_lit
                                                                                                                                                38399)
                                                                                                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                  (nat_lit
                                                                                                                                                    69)
                                                                                                                                                  (1 :
                                                                                                                                                    ℝ))
                                                                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                  (nat_lit
                                                                                                                                                    100)
                                                                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                    false
                                                                                                                                                    (nat_lit
                                                                                                                                                      2)
                                                                                                                                                    (nat_lit
                                                                                                                                                      1)))
                                                                                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                  (1 :
                                                                                                                                                    ℝ)
                                                                                                                                                  (nat_lit
                                                                                                                                                    69)
                                                                                                                                                  _p90)
                                                                                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                                  (nat_lit
                                                                                                                                                    100)
                                                                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                    _p87))
                                                                                                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                    (nat_lit
                                                                                                                                                      69)
                                                                                                                                                    (1 :
                                                                                                                                                      ℝ))
                                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                    (nat_lit
                                                                                                                                                      100)
                                                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                      false
                                                                                                                                                      (nat_lit
                                                                                                                                                        2)
                                                                                                                                                      (nat_lit
                                                                                                                                                        1)))
                                                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                                    (nat_lit
                                                                                                                                                      69)
                                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                      _p96))
                                                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                      false
                                                                                                                                                      (nat_lit
                                                                                                                                                        2)
                                                                                                                                                      (nat_lit
                                                                                                                                                        1))
                                                                                                                                                    (nat_lit
                                                                                                                                                      100)
                                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                      _p94))
                                                                                                                                                  (nat_lit
                                                                                                                                                    0)
                                                                                                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                                                                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                        (nat_lit
                                                                                                                                                          69)
                                                                                                                                                        (1 :
                                                                                                                                                          ℝ))
                                                                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                        (nat_lit
                                                                                                                                                          100)
                                                                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                                                                          false
                                                                                                                                                          (2 :
                                                                                                                                                            ℝ)))
                                                                                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                        (1 :
                                                                                                                                                          ℝ)
                                                                                                                                                        (nat_lit
                                                                                                                                                          69)
                                                                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                          _p96))
                                                                                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                                        (nat_lit
                                                                                                                                                          100)
                                                                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                          _p95))
                                                                                                                                                      Transcendence.Arith.Scl.Rules.log_two_false.1)
                                                                                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                                      (nat_lit
                                                                                                                                                        99)
                                                                                                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                                                                          false
                                                                                                                                                          (2 :
                                                                                                                                                            ℝ))
                                                                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                          false
                                                                                                                                                          (nat_lit
                                                                                                                                                            2)
                                                                                                                                                          (nat_lit
                                                                                                                                                            1))
                                                                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                          _p95)
                                                                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                          _p94)
                                                                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K2
                                                                                                                                                          false))))
                                                                                                                                                  (Eq.refl
                                                                                                                                                    true))))
                                                                                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                                (nat_lit
                                                                                                                                                  99)
                                                                                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                    (nat_lit
                                                                                                                                                      61479)
                                                                                                                                                    (1 :
                                                                                                                                                      ℝ))
                                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                    (nat_lit
                                                                                                                                                      6400)
                                                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                      false
                                                                                                                                                      (nat_lit
                                                                                                                                                        15625)
                                                                                                                                                      (nat_lit
                                                                                                                                                        1)))
                                                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                    (1 :
                                                                                                                                                      ℝ)
                                                                                                                                                    (nat_lit
                                                                                                                                                      61479)
                                                                                                                                                    _p90)
                                                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                                    (nat_lit
                                                                                                                                                      6400)
                                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                      _p86))
                                                                                                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                      (nat_lit
                                                                                                                                                        61479)
                                                                                                                                                      (1 :
                                                                                                                                                        ℝ))
                                                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                      (nat_lit
                                                                                                                                                        6400)
                                                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                        false
                                                                                                                                                        (nat_lit
                                                                                                                                                          15625)
                                                                                                                                                        (nat_lit
                                                                                                                                                          1)))
                                                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                                      (nat_lit
                                                                                                                                                        61479)
                                                                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                        _p102))
                                                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                        false
                                                                                                                                                        (nat_lit
                                                                                                                                                          15625)
                                                                                                                                                        (nat_lit
                                                                                                                                                          1))
                                                                                                                                                      (nat_lit
                                                                                                                                                        6400)
                                                                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                        _p101))
                                                                                                                                                    (nat_lit
                                                                                                                                                      1)
                                                                                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                                        (nat_lit
                                                                                                                                                          5)
                                                                                                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                            (nat_lit
                                                                                                                                                              20493)
                                                                                                                                                            (1 :
                                                                                                                                                              ℝ))
                                                                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                            (nat_lit
                                                                                                                                                              12800)
                                                                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                              false
                                                                                                                                                              (nat_lit
                                                                                                                                                                5)
                                                                                                                                                              (nat_lit
                                                                                                                                                                1)))
                                                                                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                            (1 :
                                                                                                                                                              ℝ)
                                                                                                                                                            (nat_lit
                                                                                                                                                              20493)
                                                                                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                              _p102))
                                                                                                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                                            (nat_lit
                                                                                                                                                              12800)
                                                                                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                              _p100))
                                                                                                                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                              (nat_lit
                                                                                                                                                                20493)
                                                                                                                                                              (1 :
                                                                                                                                                                ℝ))
                                                                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                              (nat_lit
                                                                                                                                                                12800)
                                                                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                                false
                                                                                                                                                                (nat_lit
                                                                                                                                                                  5)
                                                                                                                                                                (nat_lit
                                                                                                                                                                  1)))
                                                                                                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                                              (nat_lit
                                                                                                                                                                20493)
                                                                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                                _p108))
                                                                                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                                false
                                                                                                                                                                (nat_lit
                                                                                                                                                                  5)
                                                                                                                                                                (nat_lit
                                                                                                                                                                  1))
                                                                                                                                                              (nat_lit
                                                                                                                                                                12800)
                                                                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                                _p106))
                                                                                                                                                            (nat_lit
                                                                                                                                                              1)
                                                                                                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                                                (nat_lit
                                                                                                                                                                  593)
                                                                                                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                                    (nat_lit
                                                                                                                                                                      69)
                                                                                                                                                                    (1 :
                                                                                                                                                                      ℝ))
                                                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                                    (nat_lit
                                                                                                                                                                      100)
                                                                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                                                                      false
                                                                                                                                                                      (2 :
                                                                                                                                                                        ℝ)))
                                                                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                                    (1 :
                                                                                                                                                                      ℝ)
                                                                                                                                                                    (nat_lit
                                                                                                                                                                      69)
                                                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                                      _p108))
                                                                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                                                    (nat_lit
                                                                                                                                                                      100)
                                                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                                      _p107))
                                                                                                                                                                  Transcendence.Arith.Scl.Rules.log_two_false.1))
                                                                                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                                                (nat_lit
                                                                                                                                                                  99)
                                                                                                                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                                    (nat_lit
                                                                                                                                                                      594)
                                                                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                                                                      false
                                                                                                                                                                      (2 :
                                                                                                                                                                        ℝ)))
                                                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                                    (nat_lit
                                                                                                                                                                      256)
                                                                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                                      false
                                                                                                                                                                      (nat_lit
                                                                                                                                                                        5)
                                                                                                                                                                      (nat_lit
                                                                                                                                                                        1)))
                                                                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                                                                      false
                                                                                                                                                                      (2 :
                                                                                                                                                                        ℝ))
                                                                                                                                                                    (nat_lit
                                                                                                                                                                      594)
                                                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                                      _p107))
                                                                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                                                                    (nat_lit
                                                                                                                                                                      256)
                                                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                                      _p106))
                                                                                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                                                                                                      false
                                                                                                                                                                      (nat_lit
                                                                                                                                                                        5)
                                                                                                                                                                      (nat_lit
                                                                                                                                                                        256)
                                                                                                                                                                      (nat_lit
                                                                                                                                                                        594)
                                                                                                                                                                      (nat_lit
                                                                                                                                                                        595)
                                                                                                                                                                      (Eq.refl
                                                                                                                                                                        true)
                                                                                                                                                                      (Eq.refl
                                                                                                                                                                        true)).1)))
                                                                                                                                                            (Eq.refl
                                                                                                                                                              true))))
                                                                                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                                        (nat_lit
                                                                                                                                                          12799)
                                                                                                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                            (nat_lit
                                                                                                                                                              6)
                                                                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                              false
                                                                                                                                                              (nat_lit
                                                                                                                                                                5)
                                                                                                                                                              (nat_lit
                                                                                                                                                                1)))
                                                                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                            false
                                                                                                                                                            (nat_lit
                                                                                                                                                              15625)
                                                                                                                                                            (nat_lit
                                                                                                                                                              1))
                                                                                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                              false
                                                                                                                                                              (nat_lit
                                                                                                                                                                5)
                                                                                                                                                              (nat_lit
                                                                                                                                                                1))
                                                                                                                                                            (nat_lit
                                                                                                                                                              6)
                                                                                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                              _p100))
                                                                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                            _p101)
                                                                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.Kpower
                                                                                                                                                            false
                                                                                                                                                            (nat_lit
                                                                                                                                                              15625)
                                                                                                                                                            (nat_lit
                                                                                                                                                              6)
                                                                                                                                                            (nat_lit
                                                                                                                                                              5)
                                                                                                                                                            (Eq.refl
                                                                                                                                                              true)))))
                                                                                                                                                    (Eq.refl
                                                                                                                                                      true))))
                                                                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                                (nat_lit
                                                                                                                                                  639999)
                                                                                                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                      (nat_lit
                                                                                                                                                        6)
                                                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                        false
                                                                                                                                                        (nat_lit
                                                                                                                                                          2)
                                                                                                                                                        (nat_lit
                                                                                                                                                          1)))
                                                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                      false
                                                                                                                                                      (nat_lit
                                                                                                                                                        15625)
                                                                                                                                                      (nat_lit
                                                                                                                                                        1)))
                                                                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                    false
                                                                                                                                                    (nat_lit
                                                                                                                                                      1000000)
                                                                                                                                                    (nat_lit
                                                                                                                                                      1))
                                                                                                                                                  (Transcendence.Arith.Scl.Pack.addM
                                                                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                                      (nat_lit
                                                                                                                                                        6)
                                                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                        false
                                                                                                                                                        (nat_lit
                                                                                                                                                          2)
                                                                                                                                                        (nat_lit
                                                                                                                                                          1)))
                                                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                      false
                                                                                                                                                      (nat_lit
                                                                                                                                                        15625)
                                                                                                                                                      (nat_lit
                                                                                                                                                        1))
                                                                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                                        false
                                                                                                                                                        (nat_lit
                                                                                                                                                          2)
                                                                                                                                                        (nat_lit
                                                                                                                                                          1))
                                                                                                                                                      (nat_lit
                                                                                                                                                        6)
                                                                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                        _p87))
                                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                      _p86))
                                                                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                    _p88)
                                                                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct
                                                                                                                                                    false
                                                                                                                                                    (nat_lit
                                                                                                                                                      1000000)
                                                                                                                                                    (nat_lit
                                                                                                                                                      6)
                                                                                                                                                    (nat_lit
                                                                                                                                                      2)
                                                                                                                                                    (nat_lit
                                                                                                                                                      15625)
                                                                                                                                                    (Eq.refl
                                                                                                                                                      true)
                                                                                                                                                    (Eq.refl
                                                                                                                                                      true))))))
                                                                                                                                          (Eq.refl
                                                                                                                                            true)))
                                                                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                        (nat_lit
                                                                                                                                          255)
                                                                                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                                            false
                                                                                                                                            (nat_lit
                                                                                                                                              1000000)
                                                                                                                                            (nat_lit
                                                                                                                                              1))
                                                                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                                                                            false
                                                                                                                                            (↑(1000000 :
                                                                                                                                                  ℕ) :
                                                                                                                                              ℝ))
                                                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                            _p80)
                                                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                            _p79)
                                                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.liftUnit
                                                                                                                                            false
                                                                                                                                            (↑(1000000 :
                                                                                                                                                  ℕ) :
                                                                                                                                              ℝ)
                                                                                                                                            false
                                                                                                                                            (nat_lit
                                                                                                                                              1000000)
                                                                                                                                            (nat_lit
                                                                                                                                              1)
                                                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                                                              (1000000 :
                                                                                                                                                ℕ))))))
                                                                                                                                    (Eq.refl
                                                                                                                                      true)))
                                                                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                  (nat_lit
                                                                                                                                    255)
                                                                                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                                      false
                                                                                                                                      (↑(1000000 :
                                                                                                                                            ℕ) :
                                                                                                                                        ℝ))
                                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                                      false
                                                                                                                                      (↑(Params.q
                                                                                                                                            p) :
                                                                                                                                        ℝ))
                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                      _p75)
                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                      _p74)
                                                                                                                                    (Transcendence.Arith.Scl.liftLe
                                                                                                                                      false
                                                                                                                                      (↑(1000000 :
                                                                                                                                            ℕ) :
                                                                                                                                        ℝ)
                                                                                                                                      (↑(Params.q
                                                                                                                                            p) :
                                                                                                                                        ℝ)
                                                                                                                                      (Transcendence.Arith.Scl.Asym.natLe
                                                                                                                                        (1000000 :
                                                                                                                                          ℕ)
                                                                                                                                        (Params.q
                                                                                                                                          p)
                                                                                                                                        (Params.bounds
                                                                                                                                              p).1.1)
                                                                                                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                                                                                        (↑(1000000 :
                                                                                                                                              ℕ) :
                                                                                                                                          ℝ)
                                                                                                                                        (Transcendence.Arith.Scl.Pack.zeroP
                                                                                                                                          (Transcendence.Arith.Scl.Pack.envOf
                                                                                                                                            _p23))
                                                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                          _p24)
                                                                                                                                        (nat_lit
                                                                                                                                          0)
                                                                                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                            (nat_lit
                                                                                                                                              999999)
                                                                                                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                                                                                                              (1 :
                                                                                                                                                ℝ)
                                                                                                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                                                                                                (Transcendence.Arith.Scl.Pack.envOf
                                                                                                                                                  _p23))
                                                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                                _p25)
                                                                                                                                              Transcendence.Arith.Scl.Rules.one_rule))
                                                                                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                              (nat_lit
                                                                                                                                                1000000)
                                                                                                                                              (1 :
                                                                                                                                                ℝ))
                                                                                                                                            (↑(1000000 :
                                                                                                                                                  ℕ) :
                                                                                                                                              ℝ)
                                                                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                              (1 :
                                                                                                                                                ℝ)
                                                                                                                                              (nat_lit
                                                                                                                                                1000000)
                                                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                                _p25))
                                                                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                              _p24)
                                                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                                                              (↑(1000000 :
                                                                                                                                                    ℕ) :
                                                                                                                                                ℝ)
                                                                                                                                              (1 :
                                                                                                                                                ℝ)
                                                                                                                                              false
                                                                                                                                              (nat_lit
                                                                                                                                                1000000)
                                                                                                                                              (nat_lit
                                                                                                                                                0)
                                                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                                                                (1000000 :
                                                                                                                                                  ℕ)))))
                                                                                                                                        (Eq.refl
                                                                                                                                          true))))))
                                                                                                                              (Eq.refl
                                                                                                                                true)))
                                                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                                                            (nat_lit
                                                                                                                              255)
                                                                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                                              (Transcendence.Arith.Scl.Rules.L
                                                                                                                                false
                                                                                                                                (↑(Params.q
                                                                                                                                      p) :
                                                                                                                                  ℝ))
                                                                                                                              (Transcendence.Arith.Scl.Rules.L
                                                                                                                                false
                                                                                                                                (↑(Params.B
                                                                                                                                      p) :
                                                                                                                                  ℝ))
                                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                _p69)
                                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                _p70)
                                                                                                                              (Transcendence.Arith.Scl.liftLe
                                                                                                                                false
                                                                                                                                (↑(Params.q
                                                                                                                                      p) :
                                                                                                                                  ℝ)
                                                                                                                                (↑(Params.B
                                                                                                                                      p) :
                                                                                                                                  ℝ)
                                                                                                                                (Transcendence.Arith.Scl.Asym.natLe
                                                                                                                                  (Params.q
                                                                                                                                    p)
                                                                                                                                  (Params.B
                                                                                                                                    p)
                                                                                                                                  (Params.bounds
                                                                                                                                          p).1.2.1)
                                                                                                                                (Transcendence.Arith.Scl.chainSW
                                                                                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                                                                                  (↑(1000000 :
                                                                                                                                        ℕ) :
                                                                                                                                    ℝ)
                                                                                                                                  (↑(Params.q
                                                                                                                                        p) :
                                                                                                                                    ℝ)
                                                                                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                                                                                    (↑(1000000 :
                                                                                                                                          ℕ) :
                                                                                                                                      ℝ)
                                                                                                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                                                                                                      (Transcendence.Arith.Scl.Pack.envOf
                                                                                                                                        _p23))
                                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                      _p24)
                                                                                                                                    (nat_lit
                                                                                                                                      0)
                                                                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                                                                        (nat_lit
                                                                                                                                          999999)
                                                                                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                                                                                                          (1 :
                                                                                                                                            ℝ)
                                                                                                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                                                                                                            (Transcendence.Arith.Scl.Pack.envOf
                                                                                                                                              _p23))
                                                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                            _p25)
                                                                                                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                                                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                                          (nat_lit
                                                                                                                                            1000000)
                                                                                                                                          (1 :
                                                                                                                                            ℝ))
                                                                                                                                        (↑(1000000 :
                                                                                                                                              ℕ) :
                                                                                                                                          ℝ)
                                                                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                                          (1 :
                                                                                                                                            ℝ)
                                                                                                                                          (nat_lit
                                                                                                                                            1000000)
                                                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                                            _p25))
                                                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                                          _p24)
                                                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                                                          (↑(1000000 :
                                                                                                                                                ℕ) :
                                                                                                                                            ℝ)
                                                                                                                                          (1 :
                                                                                                                                            ℝ)
                                                                                                                                          false
                                                                                                                                          (nat_lit
                                                                                                                                            1000000)
                                                                                                                                          (nat_lit
                                                                                                                                            0)
                                                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                                                            (1000000 :
                                                                                                                                              ℕ)))))
                                                                                                                                    (Eq.refl
                                                                                                                                      true))
                                                                                                                                  (Transcendence.Arith.Scl.Asym.natLe
                                                                                                                                    (1000000 :
                                                                                                                                      ℕ)
                                                                                                                                    (Params.q
                                                                                                                                      p)
                                                                                                                                    (Params.bounds
                                                                                                                                          p).1.1))))))
                                                                                                                        (Eq.refl
                                                                                                                          true))))
                                                                                                                  (Transcendence.Arith.Scl.Pack.mul
                                                                                                                    (nat_lit
                                                                                                                      255)
                                                                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                        (nat_lit
                                                                                                                          4)
                                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                                          false
                                                                                                                          (↑(Params.B
                                                                                                                                p) :
                                                                                                                            ℝ)))
                                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                                        false
                                                                                                                        ((↑(Params.B
                                                                                                                                p) :
                                                                                                                            ℝ) ^
                                                                                                                          (4 :
                                                                                                                            ℕ)))
                                                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                                          false
                                                                                                                          (↑(Params.B
                                                                                                                                p) :
                                                                                                                            ℝ))
                                                                                                                        (nat_lit
                                                                                                                          4)
                                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                          _p64))
                                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                        _p63)
                                                                                                                      (Transcendence.Arith.Scl.Rules.npowLit
                                                                                                                              false
                                                                                                                              (↑(Params.B
                                                                                                                                    p) :
                                                                                                                                ℝ)
                                                                                                                              (4 :
                                                                                                                                ℕ)
                                                                                                                              (Eq.refl
                                                                                                                                true)).2.2.1)))
                                                                                                                (Eq.refl
                                                                                                                  true))))
                                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                                            (nat_lit 63)
                                                                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                (nat_lit
                                                                                                                  65536)
                                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                                  false
                                                                                                                  ((↑(Params.B
                                                                                                                          p) :
                                                                                                                      ℝ) ^
                                                                                                                    (4 :
                                                                                                                      ℕ))))
                                                                                                              (Transcendence.Arith.Scl.RealTerm.add
                                                                                                                ((↑(Params.B
                                                                                                                        p) :
                                                                                                                    ℝ) ^
                                                                                                                  (4 :
                                                                                                                    ℕ))
                                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                  (nat_lit
                                                                                                                    1048576)
                                                                                                                  (1 :
                                                                                                                    ℝ)))
                                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                                  false
                                                                                                                  ((↑(Params.B
                                                                                                                          p) :
                                                                                                                      ℝ) ^
                                                                                                                    (4 :
                                                                                                                      ℕ)))
                                                                                                                (nat_lit
                                                                                                                  65536)
                                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                  _p203))
                                                                                                              (Transcendence.Arith.Scl.Pack.addP
                                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                  _p204)
                                                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                  (nat_lit
                                                                                                                    1048576)
                                                                                                                  _p206))
                                                                                                              ((Transcendence.Arith.Scl.Rules.log_rules
                                                                                                                      false
                                                                                                                      ((↑(Params.B
                                                                                                                              p) :
                                                                                                                          ℝ) ^
                                                                                                                        (4 :
                                                                                                                          ℕ))).2.1
                                                                                                                (Transcendence.Arith.Scl.Rules.powEvenRules
                                                                                                                    (↑(Params.B
                                                                                                                          p) :
                                                                                                                      ℝ)
                                                                                                                    (4 :
                                                                                                                      ℕ)
                                                                                                                    (Transcendence.Arith.Scl.Rules.powEven
                                                                                                                      (nat_lit
                                                                                                                        2))).1))))
                                                                                                        (Eq.refl true))
                                                                                                      (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                          false
                                                                                                          (Real.exp
                                                                                                            ((↑(Params.B
                                                                                                                    p) :
                                                                                                                ℝ) ^
                                                                                                              (4 : ℕ))))
                                                                                                        ((↑(Params.B
                                                                                                                p) :
                                                                                                            ℝ) ^
                                                                                                          (4 : ℕ))
                                                                                                        (Transcendence.Arith.Scl.Rules.exp_false
                                                                                                            ((↑(Params.B
                                                                                                                    p) :
                                                                                                                ℝ) ^
                                                                                                              (4 :
                                                                                                                ℕ))).2))))
                                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 65536)
                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                      false
                                                                                                      (Real.exp
                                                                                                        ((↑(Params.B
                                                                                                                p) :
                                                                                                            ℝ) ^
                                                                                                          (4 : ℕ)))))
                                                                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                                                                    (Real.exp
                                                                                                      ((↑(Params.B p) :
                                                                                                          ℝ) ^
                                                                                                        (4 : ℕ)))
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 1048576)
                                                                                                      (1 : ℝ)))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                      false
                                                                                                      (Real.exp
                                                                                                        ((↑(Params.B
                                                                                                                p) :
                                                                                                            ℝ) ^
                                                                                                          (4 : ℕ))))
                                                                                                    (nat_lit 65536)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                      _p197))
                                                                                                  (Transcendence.Arith.Scl.Pack.addP
                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                      _p196)
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                      (nat_lit 1048576)
                                                                                                      _p199))
                                                                                                  ((Transcendence.Arith.Scl.Rules.log_rules
                                                                                                          false
                                                                                                          (Real.exp
                                                                                                            ((↑(Params.B
                                                                                                                    p) :
                                                                                                                ℝ) ^
                                                                                                              (4 :
                                                                                                                ℕ)))).2.1
                                                                                                    (Transcendence.Arith.Scl.RealTerm.weaken
                                                                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                                                                      (Real.exp
                                                                                                        ((↑(Params.B
                                                                                                                p) :
                                                                                                            ℝ) ^
                                                                                                          (4 : ℕ)))
                                                                                                      (Transcendence.Arith.Scl.Rules.exp_false
                                                                                                          ((↑(Params.B
                                                                                                                  p) :
                                                                                                              ℝ) ^
                                                                                                            (4 :
                                                                                                              ℕ))).1))))
                                                                                              (Eq.refl true))
                                                                                            (Transcendence.Arith.Scl.RealTerm.weaken
                                                                                              (Real.exp
                                                                                                ((↑(Params.B p) : ℝ) ^
                                                                                                  (4 : ℕ)))
                                                                                              ((↑((3 : ℕ) *
                                                                                                      Params.m p ^
                                                                                                        (2 : ℕ)) :
                                                                                                  ℝ) +
                                                                                                (3 : ℝ))
                                                                                              (Transcendence.Arith.Scl.Asym.realNLe
                                                                                                ((↑((3 : ℕ) *
                                                                                                        Params.m p ^
                                                                                                          (2 : ℕ)) :
                                                                                                    ℝ) +
                                                                                                  (3 : ℝ))
                                                                                                (Real.exp
                                                                                                  ((↑(Params.B p) : ℝ) ^
                                                                                                    (4 : ℕ)))
                                                                                                h))))
                                                                                        (Transcendence.Arith.Scl.Pack.ofEq
                                                                                          ((↑((3 : ℕ) *
                                                                                                  Params.m p ^
                                                                                                    (2 : ℕ)) :
                                                                                              ℝ) +
                                                                                            (3 : ℝ))
                                                                                          (Transcendence.Arith.Scl.RealTerm.add
                                                                                            (↑((3 : ℕ) *
                                                                                                  Params.m p ^
                                                                                                    (2 : ℕ)) :
                                                                                              ℝ)
                                                                                            (3 : ℝ))
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p188)
                                                                                          (Transcendence.Arith.Scl.Pack.addP
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p190)
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p189))
                                                                                          (Transcendence.Arith.Scl.Rules.add_rule
                                                                                            (↑((3 : ℕ) *
                                                                                                  Params.m p ^
                                                                                                    (2 : ℕ)) :
                                                                                              ℝ)
                                                                                            (3 : ℝ)))))
                                                                                    (Eq.refl true)))
                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                  (nat_lit 167435567097)
                                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                                    (1 : ℝ)
                                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                                      (Transcendence.Arith.Scl.Pack.envOf
                                                                                        _p179))
                                                                                    _p183
                                                                                    Transcendence.Arith.Scl.Rules.one_rule))))
                                                                            (Eq.refl true))))
                                                                      (Eq.refl true))))))))))
                                                    (Eq.refl true)))))))))
                                    (Eq.refl true)))))))))
                    (Eq.refl true)))))))))
    (Eq.refl true)
)
  · intro i j hij
    apply fm
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN.le
  · simpa
  · simpa [hN.ne']
  · intro i
    refine (hf _ _ (by gcongr; exact Nat.le_succ _)).trans ?_
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      add_div, add_sub_cancel_left]
    have hspan : H p - L p = 4 * ρ p := by rw [H, L]; ring
    rw [hspan]
    exact (
Classical.byContradiction
  fun
    (h :
      ¬(4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)) * ((1 : ℝ) / (↑(Params.m p ^ (2 : ℕ)) : ℝ)) ≤
          (1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) / (100 : ℝ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 29046896));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (100 : ℝ)⁻¹))
      _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
      _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)) * ((1 : ℝ) / (↑(Params.m p ^ (2 : ℕ)) : ℝ))))
      _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)))) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
      _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹)) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100)) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
      _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
      _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p14;
  let _p16 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹))
      _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)) _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹) _p17;
  let _p19 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
      _p18;
  let _p20 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
      _p19;
  let _p21 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p ^ (2 : ℕ)) : ℝ)) _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)⁻¹) _p21;
  let _p23 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p22;
  let _p24 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
      _p23;
  let _p25 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p25;
  let _p27 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)) _p26;
  let _p28 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) ^ (2 : ℕ))) _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) _p28;
  let _p30 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))) _p29;
  let _p31 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p30;
  let _p32 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))) _p31;
  let _p33 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))) _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.full _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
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
  let _p53 := Transcendence.Arith.Scl.Pack.tail _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.tail _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.tail _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.tail _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.tail _p58;
  let _p60 := Transcendence.Arith.Scl.Pack.tail _p59;
  let _p61 := Transcendence.Arith.Scl.Pack.tail _p60;
  let _p62 := Transcendence.Arith.Scl.Pack.tail _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
  let _p64 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (100 : ℝ)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p65 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹) _p64;
  let _p66 := Transcendence.Arith.Scl.Pack.full _p65;
  let _p67 := Transcendence.Arith.Scl.Pack.tail _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.atomM _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.atomP _p66;
  let _p70 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) * (↑(Params.q p) : ℝ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 44));
  let _p71 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) _p70;
  let _p72 := Transcendence.Arith.Scl.Pack.full _p71;
  let _p73 := Transcendence.Arith.Scl.Pack.tail _p72;
  let _p74 := Transcendence.Arith.Scl.Pack.atomM _p73;
  let _p75 := Transcendence.Arith.Scl.Pack.atomP _p72;
  let _p76 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p77 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p76;
  let _p78 := Transcendence.Arith.Scl.Pack.full _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.tail _p78;
  let _p80 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p81 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p) : ℝ) _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.full _p81;
  let _p83 := Transcendence.Arith.Scl.Pack.tail _p82;
  let _p84 := Transcendence.Arith.Scl.Pack.tail _p63;
  let _p85 := Transcendence.Arith.Scl.Pack.tail _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.tail _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.tail _p86;
  let _p88 := Transcendence.Arith.Scl.Pack.atomP _p44;
  let _p89 := Transcendence.Arith.Scl.Pack.atomM _p41;
  let _p90 := Transcendence.Arith.Scl.Pack.atomM _p86;
  let _p91 := Transcendence.Arith.Scl.Pack.atomP _p36;
  let _p92 := Transcendence.Arith.Scl.Pack.atomP _p41;
  let _p93 := Transcendence.Arith.Scl.Pack.atomP _p54;
  let _p94 := Transcendence.Arith.Scl.Pack.atomP _p38;
  let _p95 := Transcendence.Arith.Scl.Pack.atomP _p50;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.Rules.L true
                    ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                      (100 : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Rules.L true
                    ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)) * ((1 : ℝ) / (↑(Params.m p ^ (2 : ℕ)) : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p63) (Transcendence.Arith.Scl.Pack.atomP _p61)
                  (Transcendence.Arith.Scl.liftLt true
                    ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                      (100 : ℝ)⁻¹)
                    ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)) * ((1 : ℝ) / (↑(Params.m p ^ (2 : ℕ)) : ℝ)))
                    (Transcendence.Arith.Scl.Asym.realNLe
                      ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)) * ((1 : ℝ) / (↑(Params.m p ^ (2 : ℕ)) : ℝ)))
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) /
                        (100 : ℝ))
                      h)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                        (100 : ℝ)⁻¹)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p65)) _p68 (nat_lit 99)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p65)) _p69
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            ((Transcendence.Arith.Scl.Rules.inv_rules true
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                              ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p71)) _p74
                                  (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p71))
                                        _p75
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p77))
                                            (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p79)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                (↑(1000000 : ℕ) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p79))
                                                (Transcendence.Arith.Scl.Pack.atomP _p78)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                  false (nat_lit 1000000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                            (Params.lower p).1))))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                        (Transcendence.Arith.Scl.Pack.atomM _p72))
                                      (Transcendence.Arith.Scl.Pack.atomP _p73)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                        (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                          (nat_lit 10) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                  ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                        (↑(Params.B p) : ℝ)).1
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p81))
                                        (Transcendence.Arith.Scl.Pack.atomM _p83) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.m p) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p81))
                                              (Transcendence.Arith.Scl.Pack.atomP _p82)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                  ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                          (500 : ℕ) (Eq.refl true)).2.1
                                                    (Transcendence.Arith.Scl.chainSW
                                                      Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                      (↑(Params.B p) : ℝ)
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                        (↑(Params.q p) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroP
                                                            (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                          (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                                  (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p79)
                                                                Transcendence.Arith.Scl.Rules.one_rule))
                                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                                (1 : ℝ))
                                                              (↑(1000000 : ℕ) : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                (nat_lit 1000000)
                                                                (Transcendence.Arith.Scl.Pack.atomM _p79))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p78)
                                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                                (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                  (1000000 : ℕ)))))
                                                          (Eq.refl true))
                                                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                          (Params.lower p).1))
                                                      (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                        (Params.lower p).2.1)))
                                                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                    (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                                (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                  (Params.m p) (Params.lower p).2.2.1))))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                            (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                              (Transcendence.Arith.Scl.Pack.atomM _p82))
                                            (Transcendence.Arith.Scl.Pack.atomP _p83)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                              (nat_lit 4) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                                          (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                (Transcendence.Arith.Scl.Pack.atomP _p79)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                              (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p79))
                                              (Transcendence.Arith.Scl.Pack.atomP _p78)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                false (nat_lit 1000000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                          (Params.lower p).1))
                                      (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                        (Params.lower p).2.1)))
                                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                    (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                            (Transcendence.Arith.Scl.RealTerm.eqGe
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                (nat_lit 1) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                  (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (100 : ℝ)⁻¹))
                          (Transcendence.Arith.Scl.Pack.atomM _p66)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) (Transcendence.Arith.Scl.Pack.atomP _p67))
                          (Transcendence.Arith.Scl.Rules.Scale.linear
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (100 : ℝ)⁻¹)
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                            false (nat_lit 1) (nat_lit 99)
                            (Transcendence.Arith.Scl.Rules.Scale.right
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                              (100 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 100)
                              (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 2541325)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p33))
                  (Transcendence.Arith.Scl.Pack.atomP _p87) Transcendence.Arith.Scl.Rules.one_rule)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 2541325)
                (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p87) (Transcendence.Arith.Scl.Pack.atomP _p86)
                  (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p56) (Transcendence.Arith.Scl.Pack.atomP _p84)
                  (Transcendence.Arith.Scl.Rules.compareEq true (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                    (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500)
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                    (nat_lit 500) (Transcendence.Arith.Scl.Pack.atomM _p54))
                  (Transcendence.Arith.Scl.Pack.atomP _p56)
                  (Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.L true
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                  (Transcendence.Arith.Scl.Rules.L true
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                  (Transcendence.Arith.Scl.Pack.atomM _p48) (Transcendence.Arith.Scl.Pack.atomP _p62)
                  (Transcendence.Arith.Scl.Rules.compareEq true
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                    (Transcendence.Arith.Scl.Rules.Scale.linear
                      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false (nat_lit 1)
                      (nat_lit 0)
                      (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                        (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹)
                  (Transcendence.Arith.Scl.Pack.atomM _p58) (Transcendence.Arith.Scl.Pack.atomP _p49)
                  (Transcendence.Arith.Scl.Rules.compareEq true ((1 : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹)
                    (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹
                    (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹)
                      (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹ false (nat_lit 1) (nat_lit 0)
                      (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹ false
                        (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                  (Transcendence.Arith.Scl.Rules.L true
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.Pack.atomP _p47))
                  (Transcendence.Arith.Scl.Pack.atomP _p48)
                  (Transcendence.Arith.Scl.Rules.inv_rules true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)⁻¹) (Transcendence.Arith.Scl.Pack.atomM _p51)
                  (Transcendence.Arith.Scl.Pack.atomP _p45)
                  (Transcendence.Arith.Scl.Rules.compareEq true ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹) (↑(Params.q p) : ℝ)⁻¹
                    (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹) (↑(Params.q p) : ℝ)⁻¹
                      false (nat_lit 1) (nat_lit 0)
                      (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1)
                        (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p ^ (2 : ℕ)) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p49) (Transcendence.Arith.Scl.Pack.atomM _p46)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (↑(Params.m p ^ (2 : ℕ)) : ℝ)).1)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 511)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p50) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p88)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 4) (nat_lit 2) (nat_lit 2) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p45) _p89
                  (Transcendence.Arith.Scl.Rules.inv_rules true (↑(Params.q p) : ℝ)).1))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p ^ (2 : ℕ)) : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p39) (Transcendence.Arith.Scl.Pack.atomP _p46)
                  (Transcendence.Arith.Scl.Rules.compareEq true (↑(Params.m p ^ (2 : ℕ)) : ℝ)
                    ((↑(Params.m p) : ℝ) ^ (2 : ℕ)) (Transcendence.Arith.Scl.Rules.nat_pow (Params.m p) (2 : ℕ)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 764671)
                (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p90 _p88
                  (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p42) (Transcendence.Arith.Scl.Pack.atomP _p37)
                  (Transcendence.Arith.Scl.Rules.compareEq true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p)))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) ^ (2 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                      (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p38))
                    (Transcendence.Arith.Scl.Pack.atomP _p39)
                    (Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.m p) : ℝ) (2 : ℕ) (Eq.refl true)).2.2.1))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Pack.atomM _p40)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p88) _p91)
                    (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5)
                      (Eq.refl true) (Eq.refl true)))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 2990)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p90)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) _p91)
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p37) (Transcendence.Arith.Scl.Pack.atomP _p35)
                  (Transcendence.Arith.Scl.Rules.compareEq true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                    ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                    (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Params.B p) : ℝ) (↑((4 : ℕ) * Params.m p) : ℝ)
                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                      ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                      (Transcendence.Arith.Scl.Monomial.Proof.join ((↑(Params.B p) : ℝ) * (↑((4 : ℕ) * Params.m p) : ℝ))
                        ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                        ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                        (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(Params.B p) : ℝ) (↑((4 : ℕ) * Params.m p) : ℝ)
                          ((↑(Params.B p) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                          ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                          (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                          (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * Params.m p) : ℝ))
                          (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.B p) : ℝ) (1 : ℝ)
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                            (Transcendence.Arith.Scl.Monomial.Proof.left ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))
                        (Transcendence.Arith.Scl.Monomial.Proof.merge (↑((4 : ℕ) * Params.m p) : ℝ) (↑(Params.B p) : ℝ)
                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) ((↑(Params.B p) : ℝ) * (1 : ℝ))
                          ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                          (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * Params.m p) : ℝ))
                          (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                          (Transcendence.Arith.Scl.Monomial.Proof.takeR (↑(Params.B p) : ℝ)
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) (1 : ℝ) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                            (Transcendence.Arith.Scl.Monomial.Proof.right ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))))
                      (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                        ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p)))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127743)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p59)
                  (Transcendence.Arith.Scl.Pack.atomP _p85)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000)
                    (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127743)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 6)
                      (Transcendence.Arith.Scl.Pack.atomM _p44))
                    (Transcendence.Arith.Scl.Pack.atomM _p55))
                  (Transcendence.Arith.Scl.Pack.atomP _p59)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000000) (nat_lit 6) (nat_lit 2)
                    (nat_lit 15625) (Eq.refl true) (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100))
                  (Transcendence.Arith.Scl.Pack.negM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.atomP _p53))
                  (Transcendence.Arith.Scl.Pack.atomP _p57)
                  (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 100))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127743)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 6)
                    (Transcendence.Arith.Scl.Pack.atomM _p36))
                  (Transcendence.Arith.Scl.Pack.atomP _p55)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p53)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p88)
                    (Transcendence.Arith.Scl.Pack.atomP _p52))
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25)
                    (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Pack.atomM _p52) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p91)
                    (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 25) (nat_lit 2) (nat_lit 5)
                      (Eq.refl true))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 127743)
                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p85)
                    _p92
                    (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                        (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                              (Transcendence.Arith.Scl.Pack.atomP _p79) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p79))
                            (Transcendence.Arith.Scl.Pack.atomP _p78)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true)))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127743)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p89 _p93
                  (Transcendence.Arith.Scl.liftLe true (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                        (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                              (Transcendence.Arith.Scl.Pack.atomP _p79) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p79))
                            (Transcendence.Arith.Scl.Pack.atomP _p78)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p43)
                  (Transcendence.Arith.Scl.Pack.addP _p92 (Transcendence.Arith.Scl.Pack.atomP _p40))
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                        false (nat_lit 10) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 10)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                        (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                              (Transcendence.Arith.Scl.Pack.atomP _p79) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p79))
                            (Transcendence.Arith.Scl.Pack.atomP _p78)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p84)
                  _p94
                  (Transcendence.Arith.Scl.liftLe true (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p) (Params.lower p).2.2.1)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                      ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                          (↑(Params.B p) : ℝ)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                            (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                              (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                                    (Transcendence.Arith.Scl.Pack.atomP _p79) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p79))
                                  (Transcendence.Arith.Scl.Pack.atomP _p78)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                    (nat_lit 1000000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                        (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ))))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p60)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p51) _p95)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)))
                        ((1 : ℝ) / (↑(Params.q p) : ℝ)) false (nat_lit 4) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (4 : ℝ) ((1 : ℝ) / (↑(Params.q p) : ℝ)) false
                          (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)⁻¹
                      ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                      ((Transcendence.Arith.Scl.Rules.inv_rules true (↑(Params.q p) : ℝ)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                          (↑(Params.q p) : ℝ)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                            (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                                  (Transcendence.Arith.Scl.Pack.atomP _p79) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p79))
                                (Transcendence.Arith.Scl.Pack.atomP _p78)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                  (nat_lit 1000000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))
                      (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹) (↑(Params.q p) : ℝ)⁻¹
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                          (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1)
                            (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p34) (Transcendence.Arith.Scl.Pack.addP _p94 _p95)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                        (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false (nat_lit 4)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                        ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (↑(Params.B p) : ℝ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                                (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                                      (Transcendence.Arith.Scl.Pack.atomP _p79) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p79))
                                    (Transcendence.Arith.Scl.Pack.atomP _p78)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                        (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                          (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                      (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                        (Params.lower p).2.2.1)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true
                    ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)) * ((1 : ℝ) / (↑(Params.m p ^ (2 : ℕ)) : ℝ))))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ))))
                    (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (↑(Params.m p ^ (2 : ℕ)) : ℝ)⁻¹)))
                  (Transcendence.Arith.Scl.Pack.atomM _p61)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p60)
                    (Transcendence.Arith.Scl.Pack.atomP _p58))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)))
                                            ((1 : ℝ) / (↑(Params.m p ^ (2 : ℕ)) : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                    (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                        (100 : ℝ)⁻¹)
                      ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)) * ((1 : ℝ) / (↑(Params.m p ^ (2 : ℕ)) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                          (100 : ℝ)⁻¹)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p65)) _p68 (nat_lit 99)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p65)) _p69
                            (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((Transcendence.Arith.Scl.Rules.inv_rules true
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.2.2.1
                                ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).2.2.2.2.1
                                  (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p71)) _p74
                                    (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                        (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p71))
                                          _p75 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                          (Transcendence.Arith.Scl.Pack.atomM _p72))
                                        (Transcendence.Arith.Scl.Pack.atomP _p73)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                            (nat_lit 10) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Rules.nat_rules ((4 : ℕ) * Params.m p * Params.B p)).1))
                              (Transcendence.Arith.Scl.RealTerm.eqGe
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                  (nat_lit 1) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                (100 : ℝ)⁻¹))
                            (Transcendence.Arith.Scl.Pack.atomM _p66)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                              (Transcendence.Arith.Scl.Pack.atomP _p67))
                            (Transcendence.Arith.Scl.Rules.Scale.linear
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                (100 : ℝ)⁻¹)
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                              false (nat_lit 1) (nat_lit 99)
                              (Transcendence.Arith.Scl.Rules.Scale.right
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                (100 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 100)
                                (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.realNLe
                        ((4 : ℝ) * ((1 : ℝ) / (↑(Params.q p) : ℝ)) * ((1 : ℝ) / (↑(Params.m p ^ (2 : ℕ)) : ℝ)))
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) /
                          (100 : ℝ))
                        h))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p35)
                  (Transcendence.Arith.Scl.Pack.addP _p93 (Transcendence.Arith.Scl.Pack.atomP _p34))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ)
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ)
                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                        (↑(Params.B p) : ℝ)
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                          (↑(Params.q p) : ℝ)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                            (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                                  (Transcendence.Arith.Scl.Pack.atomP _p79) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p79))
                                (Transcendence.Arith.Scl.Pack.atomP _p78)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                  (nat_lit 1000000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p81))
                        (Transcendence.Arith.Scl.Pack.atomM _p83) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p81))
                              (Transcendence.Arith.Scl.Pack.atomP _p82)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                  ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                          (Eq.refl true)).2.1
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                                          (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                (Transcendence.Arith.Scl.Pack.atomP _p79)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                              (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p79))
                                              (Transcendence.Arith.Scl.Pack.atomP _p78)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                false (nat_lit 1000000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                          (Params.lower p).1))
                                      (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                        (Params.lower p).2.1)))
                                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                    (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                  (Params.lower p).2.2.1))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                              (Transcendence.Arith.Scl.Pack.atomM _p82))
                            (Transcendence.Arith.Scl.Pack.atomP _p83)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                              (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                        (Eq.refl true))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.Pack.atomM _p47)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p43)
                      (Transcendence.Arith.Scl.Pack.atomP _p42))
                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) * (↑(Params.q p) : ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p71)) _p74
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p71)) _p75
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                                    (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                                          (Transcendence.Arith.Scl.Pack.atomP _p79)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p79))
                                        (Transcendence.Arith.Scl.Pack.atomP _p78)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                              ((10 : ℝ) * (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                (Transcendence.Arith.Scl.Pack.atomM _p72))
                              (Transcendence.Arith.Scl.Pack.atomP _p73)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                  (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                (↑(Params.B p) : ℝ)).1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p81))
                                (Transcendence.Arith.Scl.Pack.atomM _p83) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.m p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p81))
                                      (Transcendence.Arith.Scl.Pack.atomP _p82)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                          ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                                  (Eq.refl true)).2.1
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p79)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                      (↑(1000000 : ℕ) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p79))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p78)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                        (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                  (Eq.refl true))
                                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                  (Params.lower p).1))
                                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                (Params.lower p).2.1)))
                                          (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                            (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                        (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                          (Params.lower p).2.2.1))))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                      (Transcendence.Arith.Scl.Pack.atomM _p82))
                                    (Transcendence.Arith.Scl.Pack.atomP _p83)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                        (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                              (↑(Params.B p) : ℝ)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                                  (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                                        (Transcendence.Arith.Scl.Pack.atomP _p79)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p79))
                                      (Transcendence.Arith.Scl.Pack.atomP _p78)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                        (nat_lit 1000000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                          (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                            (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100)))
                    (Transcendence.Arith.Scl.Rules.L true
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                        (100 : ℝ)⁻¹))
                    (Transcendence.Arith.Scl.Pack.addM
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100))
                      (Transcendence.Arith.Scl.Pack.atomM _p62) (Transcendence.Arith.Scl.Pack.atomM _p57))
                    (Transcendence.Arith.Scl.Pack.atomP _p63)
                    ((Transcendence.Arith.Scl.Rules.Scale.lift true
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                            (100 : ℝ)⁻¹)
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                          false (nat_lit 1) (nat_lit 100)
                          (Transcendence.Arith.Scl.Rules.Scale.right
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                            (100 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 100)
                            (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))
                          (Eq.refl true)).1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        ((Transcendence.Arith.Scl.Rules.inv_rules true
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                          ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) * (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p71)) _p74
                              (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p71)) _p75
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                                        (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p77))
                                              (Transcendence.Arith.Scl.Pack.atomP _p79)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p79))
                                            (Transcendence.Arith.Scl.Pack.atomP _p78)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                              false (nat_lit 1000000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                        (Params.lower p).1))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                    (Transcendence.Arith.Scl.Pack.atomM _p72))
                                  (Transcendence.Arith.Scl.Pack.atomP _p73)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                      (nat_lit 10) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                              ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                    (↑(Params.B p) : ℝ)).1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p81))
                                    (Transcendence.Arith.Scl.Pack.atomM _p83) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.m p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p81))
                                          (Transcendence.Arith.Scl.Pack.atomP _p82)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                              ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                                      (Eq.refl true)).2.1
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                        (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                            Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                              (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p79)
                                                            Transcendence.Arith.Scl.Rules.one_rule))
                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                            (1 : ℝ))
                                                          (↑(1000000 : ℕ) : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p79))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p78)
                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                            (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                            (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                      (Eq.refl true))
                                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                      (Params.lower p).1))
                                                  (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                    (Params.lower p).2.1)))
                                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                            (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                              (Params.lower p).2.2.1))))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                          (Transcendence.Arith.Scl.Pack.atomM _p82))
                                        (Transcendence.Arith.Scl.Pack.atomP _p83)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false (nat_lit 4)
                                          (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ)
                                            false (nat_lit 4) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                    (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                                      (Transcendence.Arith.Scl.Pack.atomM _p78) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p77))
                                            (Transcendence.Arith.Scl.Pack.atomP _p79)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p79))
                                          (Transcendence.Arith.Scl.Pack.atomP _p78)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                  (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                        (Transcendence.Arith.Scl.RealTerm.eqGe
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                          (Transcendence.Arith.Scl.Rules.Scale.linear
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                            (nat_lit 1) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                              (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))))))))
    (Eq.refl true)
)
  · exact ⟨⟨N, by omega⟩, by simpa [hN.ne']⟩
  · exact ⟨⟨2 * N, by omega⟩, by simpa [hN.ne']⟩

namespace Grid

variable {c : Frame p} (g : Grid c)

/-- Fan in clock coordinates, with the grid cuts. -/
def fan : Fan g.n where
  x := c.normal
  y := axis
  x_ne_zero := c.normal_ne
  diff_ne := c.normalLag_ne
  cut := g.cut
  mono := g.mono

/-- Indices of bins on the clock fan. -/
abbrev Bin := Fan.Bin g.n

lemma card_le : (Fintype.card g.Bin : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) := by
  simpa [Bin] using g.size

/-- Bin time: lower endpoint for finite bins, edge of grid for tails. -/
def time : g.Bin → ℝ
  | .back | .low => L p
  | .mid i => g.cut i.castSucc
  | .high => H p

lemma time_bounds (i : g.Bin) : L p ≤ g.time i ∧ g.time i ≤ H p := by
  have h : L p ≤ H p := by linarith only [rates p]
  cases i with
  | mid i =>
    rw [← g.first, ← g.last]
    exact ⟨g.mono (Fin.zero_le _), g.mono (Fin.le_last _)⟩
  | _ => simp [time, h]

lemma span (i j : g.Bin) : g.time i - g.time j ≤ 4 / p.q := by
  have h : H p - L p = 4 / p.q := by unfold H L ρ; ring
  exact (sub_le_sub (g.time_bounds i).2 (g.time_bounds j).1).trans_eq h

/-- End bins, assigned to the output time window. -/
def IsEnd : g.Bin → Prop
  | .mid i => c.openTime ≤ g.cut i.castSucc ∧ g.cut i.succ ≤ c.closeTime
  | _ => False

open scoped Classical in
/-- Set of indices satisfying `IsEnd`. -/
def ends : Finset g.Bin := Finset.univ.filter g.IsEnd

lemma mem_ends {i : g.Bin} : i ∈ g.ends ↔ g.IsEnd i := by
  simp [ends]

lemma end_time_ge {i : g.Bin} (h : i ∈ g.ends) : 1 + ρ p / 2 ≤ g.time i := by
  replace h := g.mem_ends.mp h
  cases i with
  | mid i => exact c.output_times.1.trans h.1
  | _ => exact h.elim

/-- Open output sector meets only closed bins assigned to that sector. -/
lemma end_of_cover {i : g.Bin} {P : Plane} (h : P ∈ g.fan.cover i)
    (hw : c.Iw.interior P) : i ∈ g.ends := by
  have he : 0 < c.ell P :=
    (mul_pos (by linarith only [rates p]) hw.1).trans_le (c.ell_output hw)
  obtain ⟨hlo, hhi⟩ := (c.interior_output_iff hw.1).mp hw
  apply g.mem_ends.mpr
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    have hs : P 0 ≤ L p * c.ell P := by
      rw [← axis_inner, ← g.first]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hs)
    exfalso
    linarith only [hlt, c.output_times, rates p]
  | high =>
    have hs : H p * c.ell P ≤ P 0 := by
      rw [← axis_inner, ← g.last]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hs.trans_lt hhi)
    exfalso
    linarith only [hlt, c.output_times, rates p]
  | mid i =>
    have hbounds : g.cut i.castSucc * c.ell P ≤ P 0 ∧ P 0 ≤ g.cut i.succ * c.ell P := by
      rw [← axis_inner]
      exact h.2
    constructor
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hbounds.2)
      obtain ⟨j, hj⟩ := g.has_openTime
      rw [← hj] at hlt ⊢
      have := g.mono.reflect_lt hlt
      exact g.mono (Nat.le_of_lt_succ this)
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hbounds.1.trans_lt hhi)
      obtain ⟨j, hj⟩ := g.has_closeTime
      rw [← hj] at hlt ⊢
      have := g.mono.reflect_lt hlt
      exact g.mono this

/-- Open bins at the end lie inside the open output sector. -/
lemma end_inside {i : g.Bin} {P : Plane} (hi : i ∈ g.ends)
    (h : P ∈ g.fan.inside i) : c.Iw.interior P := by
  replace hi := g.mem_ends.mp hi
  cases i with
  | mid i =>
    have he : 0 < c.ell P := h.1
    have hb : c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
      rw [← axis_inner]
      exact ⟨(mul_le_mul_of_nonneg_right hi.1 he.le).trans_lt h.2.1,
        h.2.2.trans_le (mul_le_mul_of_nonneg_right hi.2 he.le)⟩
    refine (c.interior_output_iff ?_).mpr hb
    exact (mul_pos (by linarith only [c.output_times, rates p]) he).trans hb.1
  | _ => exact hi.elim

/-- Timestamp test on a closed bin, with the obvious exceptions for tails. -/
lemma stamp {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i) :
    (g.time i = L p ∨ g.time i * c.ell P ≤ P 0) ∧
    (g.time i = H p ∨ P 0 ≤ (g.time i + δ p) * c.ell P) := by
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    refine ⟨.inl rfl, .inr ?_⟩
    rw [← axis_inner]
    refine h.2.trans (mul_le_mul_of_nonneg_right ?_ he.le)
    change g.cut 0 ≤ L p + _
    linarith only [g.first, rates p]
  | high =>
    refine ⟨.inr ?_, .inl rfl⟩
    rw [← axis_inner, time, ← g.last]
    exact h.2
  | mid i =>
    rw [← axis_inner]
    refine ⟨.inr h.2.1, .inr (h.2.2.trans (mul_le_mul_of_nonneg_right ?_ he.le))⟩
    change g.cut i.succ ≤ g.cut i.castSucc + _
    linarith only [g.small i]

lemma lag_of_cover {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i)
    (hl : L p * c.ell P ≤ P 0) (hh : P 0 ≤ H p * c.ell P) :
    0 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ δ p * c.ell P := by
  unfold Frame.lag
  constructor
  · exact sub_nonneg.mpr ((g.stamp he h).1.elim (fun heq ↦ heq.symm ▸ hl) id)
  · rcases (g.stamp he h).2 with heq | hle
    · rw [heq]
      exact (sub_nonpos.mpr hh).trans
        (mul_nonneg (by linarith only [rates p]) he.le)
    · linarith only [hle]

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
