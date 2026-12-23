module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Bins
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Geometry of the regular bins

* Bin count and width bounds.
* Open sector characterization.
* Negative and positive input bins.
-/

public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

theorem count_pos : 0 < p.count := by
  rw [count_eq]
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) p.U_pos) p.wf_pos)

theorem mesh_pos : 0 < p.mesh :=
  div_pos (mul_pos (by norm_num) p.U_pos) (Nat.cast_pos.mpr p.count_pos)

theorem mesh_le : p.mesh ≤ p.wf := by
  rw [mesh, div_le_iff₀ (Nat.cast_pos.mpr p.count_pos), mul_comm p.wf,
    ← div_le_iff₀ p.wf_pos]
  rw [count_eq]
  exact Nat.le_ceil _

theorem card_bin : Fintype.card p.Bin = p.count + 3 := Fan.Bin.card

theorem card_bin_le : (Fintype.card p.Bin : ℝ) ≤ p.B ^ 381 := by
  rw [p.card_bin, count_eq]
  exact (
Classical.byContradiction
  fun (h : ¬(↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ) ≤ B p ^ (381 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 108688));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ))) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ))) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * B p ^ (130 : ℕ))) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹⁻¹) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))) _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.full _p17;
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
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.atomP _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1322295288));
  let _p36 := Transcendence.Arith.Scl.Pack.Slots.cons (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ) _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.full _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1322295308));
  let _p40 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ) _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.Slots.cons (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ) _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(3 : ℕ) : ℝ) _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.full _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.atomP _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 42456055936));
  let _p49 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (381 : ℕ)) _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ))) _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.full _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.tail _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.atomP _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 696596));
  let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ))) _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.full _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.tail _p58;
  let _p60 := Transcendence.Arith.Scl.Pack.tail _p59;
  let _p61 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1956));
  let _p62 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.full _p63;
  let _p65 := Transcendence.Arith.Scl.Pack.tail _p64;
  let _p66 := Transcendence.Arith.Scl.Pack.tail _p65;
  let _p67 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p61;
  let _p68 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.full _p68;
  let _p70 := Transcendence.Arith.Scl.Pack.tail _p69;
  let _p71 := Transcendence.Arith.Scl.Pack.tail _p70;
  let _p72 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2468));
  let _p73 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p72;
  let _p74 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p73;
  let _p75 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p74;
  let _p76 := Transcendence.Arith.Scl.Pack.full _p75;
  let _p77 := Transcendence.Arith.Scl.Pack.tail _p76;
  let _p78 := Transcendence.Arith.Scl.Pack.tail _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.tail _p78;
  let _p80 := Transcendence.Arith.Scl.Pack.atomM _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 7312));
  let _p82 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p81;
  let _p83 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p82;
  let _p84 := Transcendence.Arith.Scl.Pack.full _p83;
  let _p85 := Transcendence.Arith.Scl.Pack.tail _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.tail _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5776));
  let _p88 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p87;
  let _p89 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p88;
  let _p90 := Transcendence.Arith.Scl.Pack.full _p89;
  let _p91 := Transcendence.Arith.Scl.Pack.tail _p90;
  let _p92 := Transcendence.Arith.Scl.Pack.tail _p91;
  let _p93 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p94 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p93;
  let _p95 := Transcendence.Arith.Scl.Pack.full _p94;
  let _p96 := Transcendence.Arith.Scl.Pack.tail _p95;
  let _p97 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 16));
  let _p98 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ)) _p97;
  let _p99 := Transcendence.Arith.Scl.Pack.Slots.cons (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ) _p98;
  let _p100 := Transcendence.Arith.Scl.Pack.full _p99;
  let _p101 := Transcendence.Arith.Scl.Pack.tail _p100;
  let _p102 := Transcendence.Arith.Scl.Pack.atomP _p101;
  let _p103 := Transcendence.Arith.Scl.Pack.tail _p101;
  let _p104 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2637627396));
  let _p105 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ)) _p104;
  let _p106 := Transcendence.Arith.Scl.Pack.full _p105;
  let _p107 := Transcendence.Arith.Scl.Pack.tail _p106;
  let _p108 := Transcendence.Arith.Scl.Pack.atomP _p107;
  let _p109 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2637627404));
  let _p110 := Transcendence.Arith.Scl.Pack.Slots.cons ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)) _p109;
  let _p111 := Transcendence.Arith.Scl.Pack.Slots.cons ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹) _p110;
  let _p112 := Transcendence.Arith.Scl.Pack.full _p111;
  let _p113 := Transcendence.Arith.Scl.Pack.tail _p112;
  let _p114 := Transcendence.Arith.Scl.Pack.tail _p113;
  let _p115 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 10586161184));
  let _p116 := Transcendence.Arith.Scl.Pack.Slots.cons ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)) _p115;
  let _p117 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))) _p116;
  let _p118 := Transcendence.Arith.Scl.Pack.full _p117;
  let _p119 := Transcendence.Arith.Scl.Pack.tail _p118;
  let _p120 := Transcendence.Arith.Scl.Pack.tail _p119;
  let _p121 := Transcendence.Arith.Scl.Pack.atomP _p120;
  let _p122 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5171072));
  let _p123 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹⁻¹) _p122;
  let _p124 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))) _p123;
  let _p125 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))) _p124;
  let _p126 := Transcendence.Arith.Scl.Pack.full _p125;
  let _p127 := Transcendence.Arith.Scl.Pack.tail _p126;
  let _p128 := Transcendence.Arith.Scl.Pack.tail _p127;
  let _p129 := Transcendence.Arith.Scl.Pack.tail _p128;
  let _p130 := Transcendence.Arith.Scl.Pack.atomM _p129;
  let _p131 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 212628));
  let _p132 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹⁻¹) _p131;
  let _p133 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹) _p132;
  let _p134 := Transcendence.Arith.Scl.Pack.full _p133;
  let _p135 := Transcendence.Arith.Scl.Pack.tail _p134;
  let _p136 := Transcendence.Arith.Scl.Pack.tail _p135;
  let _p137 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹) _p131;
  let _p138 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))) _p137;
  let _p139 := Transcendence.Arith.Scl.Pack.full _p138;
  let _p140 := Transcendence.Arith.Scl.Pack.tail _p139;
  let _p141 := Transcendence.Arith.Scl.Pack.tail _p140;
  let _p142 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 457128));
  let _p143 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))) _p142;
  let _p144 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p143;
  let _p145 := Transcendence.Arith.Scl.Pack.full _p144;
  let _p146 := Transcendence.Arith.Scl.Pack.tail _p145;
  let _p147 := Transcendence.Arith.Scl.Pack.tail _p146;
  let _p148 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 237768));
  let _p149 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))) _p148;
  let _p150 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p149;
  let _p151 := Transcendence.Arith.Scl.Pack.full _p150;
  let _p152 := Transcendence.Arith.Scl.Pack.tail _p151;
  let _p153 := Transcendence.Arith.Scl.Pack.tail _p152;
  let _p154 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((2 : ℝ) * B p ^ (130 : ℕ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p155 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (130 : ℕ)) _p154;
  let _p156 := Transcendence.Arith.Scl.Pack.full _p155;
  let _p157 := Transcendence.Arith.Scl.Pack.tail _p156;
  let _p158 := Transcendence.Arith.Scl.Pack.atomM _p157;
  let _p159 := Transcendence.Arith.Scl.Pack.atomP _p156;
  let _p160 := Transcendence.Arith.Scl.Pack.tail _p33;
  let _p161 := Transcendence.Arith.Scl.Pack.tail _p160;
  let _p162 := Transcendence.Arith.Scl.Pack.atomP _p27;
  let _p163 := Transcendence.Arith.Scl.Pack.atomM _p33;
  let _p164 := Transcendence.Arith.Scl.Pack.atomP _p20;
  let _p165 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p166 := Transcendence.Arith.Scl.Pack.Slots.cons (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ) _p165;
  let _p167 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(3 : ℕ) : ℝ) _p166;
  let _p168 := Transcendence.Arith.Scl.Pack.full _p167;
  let _p169 := Transcendence.Arith.Scl.Pack.tail _p168;
  let _p170 := Transcendence.Arith.Scl.Pack.tail _p169;
  let _p171 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(3 : ℕ) : ℝ) _p97;
  let _p172 := Transcendence.Arith.Scl.Pack.full _p171;
  let _p173 := Transcendence.Arith.Scl.Pack.tail _p172;
  let _p174 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 16));
  let _p175 := Transcendence.Arith.Scl.Pack.Slots.cons (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ) _p174;
  let _p176 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(3 : ℕ) : ℝ) _p175;
  let _p177 := Transcendence.Arith.Scl.Pack.full _p176;
  let _p178 := Transcendence.Arith.Scl.Pack.tail _p177;
  let _p179 := Transcendence.Arith.Scl.Pack.tail _p178;
  let _p180 := Transcendence.Arith.Scl.Pack.atomP _p178;
  let _p181 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2637627400));
  let _p182 := Transcendence.Arith.Scl.Pack.Slots.cons (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ) _p181;
  let _p183 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(3 : ℕ) : ℝ) _p182;
  let _p184 := Transcendence.Arith.Scl.Pack.full _p183;
  let _p185 := Transcendence.Arith.Scl.Pack.tail _p184;
  let _p186 := Transcendence.Arith.Scl.Pack.tail _p185;
  let _p187 := Transcendence.Arith.Scl.Pack.atomP _p186;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofLT
                (Transcendence.Arith.Scl.Rules.L true (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                (Transcendence.Arith.Scl.Pack.atomM _p32)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p31)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p34))
                (Transcendence.Arith.Scl.Rules.compareLt true false false (nat_lit 0) (nat_lit 1)
                  (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                  (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ))
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p36))
                    (Transcendence.Arith.Scl.Pack.atomM _p37) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 330573821) (1 : ℝ))
                        (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 330573821)
                          (Transcendence.Arith.Scl.Pack.atomM _p38))
                        (Transcendence.Arith.Scl.Pack.atomP _p37)
                        (Transcendence.Arith.Scl.Pack.concludeLT
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 330573821) (1 : ℝ))
                          (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 330573821) _p47)
                          (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLE (↑(3 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (1 : ℝ))
                              (Transcendence.Arith.Scl.Pack.atomM _p43)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p47)
                              (Transcendence.Arith.Scl.RealTerm.eqLe (↑(3 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (1 : ℝ))
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(3 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 3)
                                  (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (3 : ℕ)))))
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 330573824) (1 : ℝ))
                                (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 330573824)
                                  (Transcendence.Arith.Scl.Pack.atomM _p46))
                                (Transcendence.Arith.Scl.Pack.atomP _p45)
                                (Transcendence.Arith.Scl.chainSW
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 330573824) (1 : ℝ)) (B p ^ (381 : ℕ))
                                  (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 330573824) (1 : ℝ))
                                    (B p ^ (381 : ℕ)) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 330573824) _p54)
                                    (Transcendence.Arith.Scl.Pack.atomM _p52) (nat_lit 31)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                                        (Transcendence.Arith.Scl.Pack.ofLE
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 161925) (1 : ℝ))
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ))))
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 161925)
                                            (Transcendence.Arith.Scl.Pack.atomM _p53))
                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                            (Transcendence.Arith.Scl.Pack.atomP _p51))
                                          (Transcendence.Arith.Scl.Pack.concludeLE
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 161925) (1 : ℝ))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ))))
                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 161925)
                                              (Transcendence.Arith.Scl.Pack.atomP _p60))
                                            (Transcendence.Arith.Scl.Pack.scaleM
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ))) (nat_lit 32)
                                              (Transcendence.Arith.Scl.Pack.atomM _p59))
                                            (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 380)
                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                    (Transcendence.Arith.Scl.Rules.L true (B p)))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p60))
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p58))
                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                      (Transcendence.Arith.Scl.Rules.L true (B p)))
                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425)
                                                      (Transcendence.Arith.Scl.Pack.atomP _p66))
                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                      (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 32)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                    (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                          (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))))
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p66))
                                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p64))
                                                        (Transcendence.Arith.Scl.Pack.concludeLE
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                            (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))))
                                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425)
                                                            (Transcendence.Arith.Scl.Pack.atomP _p71))
                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                            (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                                            (nat_lit 32) (Transcendence.Arith.Scl.Pack.atomM _p69))
                                                          (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425)
                                                                (1 : ℝ))
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                                (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                  (nat_lit 10000) (nat_lit 1)))
                                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425)
                                                                (Transcendence.Arith.Scl.Pack.atomM _p71))
                                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p70))
                                                              (Transcendence.Arith.Scl.Pack.concludeLE
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425)
                                                                  (1 : ℝ))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                    (nat_lit 10000) (nat_lit 1)))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p79))
                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                    (nat_lit 10000) (nat_lit 1))
                                                                  (nat_lit 32)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p78))
                                                                (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                                                    (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                        (nat_lit 2) (nat_lit 1))
                                                                      _p80 (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                                      (Transcendence.Arith.Scl.chainWW (1 : ℝ)
                                                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                        (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                          (nat_lit 2) (nat_lit 1))
                                                                        (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                          (1 : ℝ)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                            (Transcendence.Arith.Scl.Rules.L true
                                                                              (2 : ℝ))
                                                                            (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                                                            Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                                                        (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                            (nat_lit 2) (nat_lit 1))
                                                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K2
                                                                            true)))))
                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 297) (1 : ℝ))
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 32)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                          (nat_lit 625) (nat_lit 1)))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 297) _p80)
                                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p76))
                                                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 297) (1 : ℝ))
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 32)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                            (nat_lit 625) (nat_lit 1)))
                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                          (nat_lit 297)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p86))
                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                            (nat_lit 625) (nat_lit 1))
                                                                          (nat_lit 32)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p85))
                                                                        (nat_lit 3)
                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 297) (1 : ℝ))
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 128)
                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                  true (nat_lit 5) (nat_lit 1)))
                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                (1 : ℝ) (nat_lit 297)
                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                  _p86))
                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                (nat_lit 128)
                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                  _p84))
                                                                              (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 297) (1 : ℝ))
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 128)
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                    true (nat_lit 5) (nat_lit 1)))
                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                  (nat_lit 297)
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p92))
                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                    true (nat_lit 5) (nat_lit 1))
                                                                                  (nat_lit 128)
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p90))
                                                                                (nat_lit 1)
                                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                                  (Transcendence.Arith.Scl.Pack.mul
                                                                                    (nat_lit 593)
                                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                                      (1 : ℝ)
                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                        true (2 : ℝ))
                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                        _p92)
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p91)
                                                                                      (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                          true (2 : ℝ))
                                                                                        (1 : ℝ)
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                            true (2 : ℝ))
                                                                                          (1 : ℝ) false (nat_lit 1)
                                                                                          (nat_lit 0)
                                                                                          Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 594)
                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                        true (2 : ℝ)))
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 256)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                        true (nat_lit 5) (nat_lit 1)))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                        true (2 : ℝ))
                                                                                      (nat_lit 594)
                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                        _p91))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                      (nat_lit 256)
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p90))
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                        true (nat_lit 5) (nat_lit 256)
                                                                                        (nat_lit 594) (nat_lit 595)
                                                                                        (Eq.refl true)
                                                                                        (Eq.refl true)).1))
                                                                                (Eq.refl true))))
                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                            (nat_lit 127)
                                                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 4)
                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                  true (nat_lit 5) (nat_lit 1)))
                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                true (nat_lit 625) (nat_lit 1))
                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                  true (nat_lit 5) (nat_lit 1))
                                                                                (nat_lit 4)
                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                  _p84))
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p85)
                                                                              (Transcendence.Arith.Scl.Rules.Scale.Kpower
                                                                                true (nat_lit 625) (nat_lit 4)
                                                                                (nat_lit 5) (Eq.refl true)))))
                                                                        (Eq.refl true)))
                                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                        (Transcendence.Arith.Scl.RealTerm.add
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 4)
                                                                            (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                              (nat_lit 2) (nat_lit 1)))
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                            (nat_lit 625) (nat_lit 1)))
                                                                        (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                          (nat_lit 10000) (nat_lit 1))
                                                                        (Transcendence.Arith.Scl.Pack.addM
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 4)
                                                                            (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                              (nat_lit 2) (nat_lit 1)))
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                            (nat_lit 625) (nat_lit 1))
                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                            (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                              (nat_lit 2) (nat_lit 1))
                                                                            (nat_lit 4)
                                                                            (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p76))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p78)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.Kproduct
                                                                          true (nat_lit 10000) (nat_lit 4) (nat_lit 2)
                                                                          (nat_lit 625) (Eq.refl true)
                                                                          (Eq.refl true))))))
                                                                (Eq.refl true)))
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                  (nat_lit 10000) (nat_lit 1))
                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                  ((10 : ℝ) ^ (4 : ℕ)))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p70)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p69)
                                                                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true
                                                                  ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000) (nat_lit 1)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                    (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                      (nat_lit 10)))))))
                                                          (Eq.refl true)))
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                        (Transcendence.Arith.Scl.Pack.ofLE
                                                          (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                                          (Transcendence.Arith.Scl.Rules.L true (B p))
                                                          (Transcendence.Arith.Scl.Pack.atomM _p64)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p65)
                                                          (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ))
                                                            (B p) (B_ge p)
                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                              Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                (Transcendence.Arith.Scl.Pack.envOf _p94))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p95) (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p94))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p96)
                                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 10000) (1 : ℝ))
                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 10000)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p96))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p95)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                    ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                      (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                        (nat_lit 10))))))
                                                              (Eq.refl true))))))
                                                    (Eq.refl true))))
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381)
                                                    (Transcendence.Arith.Scl.Rules.L true (B p)))
                                                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ)))
                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                    (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 381)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p58))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p59)
                                                  (Transcendence.Arith.Scl.Rules.npowLit true (B p) (381 : ℕ)
                                                          (Eq.refl true)).2.2.1)))
                                            (Eq.refl true))))
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                        (Transcendence.Arith.Scl.Pack.ofLT
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ))))
                                          (Transcendence.Arith.Scl.RealTerm.add (B p ^ (381 : ℕ))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Pack.scaleM
                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ))) (nat_lit 65536)
                                            (Transcendence.Arith.Scl.Pack.atomM _p51))
                                          (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p52)
                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p54))
                                          ((Transcendence.Arith.Scl.Rules.log_rules true (B p ^ (381 : ℕ))).2.1
                                            ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (381 : ℕ)
                                                  (Eq.refl true)).1
                                              (Transcendence.Arith.Scl.RealTerm.weaken
                                                Transcendence.Arith.Scl.RealTerm.zero (B p)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p94))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p95) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p94))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p96)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                        ((10 : ℝ) ^ (4 : ℕ))
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p96))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p95)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                          (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                            (nat_lit 10) (nat_lit 1)
                                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                    (Eq.refl true))
                                                  (B_ge p))))))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.RealTerm.weaken (B p ^ (381 : ℕ))
                                    (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                                    (Transcendence.Arith.Scl.Asym.realNLe
                                      (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                                      (B p ^ (381 : ℕ)) h))))
                              (Transcendence.Arith.Scl.Pack.ofEq
                                (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                                (Transcendence.Arith.Scl.RealTerm.add
                                  (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ) (↑(3 : ℕ) : ℝ))
                                (Transcendence.Arith.Scl.Pack.atomM _p45)
                                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p44)
                                  (Transcendence.Arith.Scl.Pack.atomP _p43))
                                (Transcendence.Arith.Scl.Rules.nat_add
                                  ⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ (3 : ℕ)))))
                          (Eq.refl true)))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 330573820)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                          (Transcendence.Arith.Scl.Pack.atomP _p38) Transcendence.Arith.Scl.Rules.one_rule)))
                    (Eq.refl true))
                  (Transcendence.Arith.Scl.Pack.concludeLT (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ)))
                    (Transcendence.Arith.Scl.Pack.atomP _p100)
                    (Transcendence.Arith.Scl.Pack.scaleM (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ))
                      (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p101))
                    (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                        (Transcendence.Arith.Scl.RealTerm.add
                          (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ)) (1 : ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p100)
                        (Transcendence.Arith.Scl.Pack.addP _p102 (Transcendence.Arith.Scl.Pack.atomP _p103))
                        (Transcendence.Arith.Scl.Rules.nat_ceil ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹)).2.1)
                      (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                        (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p103) _p102
                        (Transcendence.Arith.Scl.Pack.concludeLE (1 : ℝ)
                          (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ)) _p108
                          (Transcendence.Arith.Scl.Pack.atomM _p106) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 659406848) (1 : ℝ))
                              (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 659406848)
                                (Transcendence.Arith.Scl.Pack.atomM _p107))
                              (Transcendence.Arith.Scl.Pack.atomP _p106)
                              (Transcendence.Arith.Scl.chainSW
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 659406848) (1 : ℝ))
                                ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ))
                                (Transcendence.Arith.Scl.Pack.concludeLT
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 659406848) (1 : ℝ))
                                  ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 659406848)
                                    (Transcendence.Arith.Scl.Pack.atomP _p114))
                                  (Transcendence.Arith.Scl.Pack.atomM _p112) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLT
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 329703424) (1 : ℝ))
                                        ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 329703424)
                                          (Transcendence.Arith.Scl.Pack.atomM _p114))
                                        (Transcendence.Arith.Scl.Pack.atomP _p113)
                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 329703424) (1 : ℝ))
                                          ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))
                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 329703424) _p121)
                                          (Transcendence.Arith.Scl.Pack.atomM _p119) (nat_lit 7)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40375) (1 : ℝ))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                                  (Transcendence.Arith.Scl.Rules.L true
                                                    ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))))
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 40375)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p120))
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 8)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p118))
                                                (Transcendence.Arith.Scl.Pack.concludeLE
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40375) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                                    (Transcendence.Arith.Scl.Rules.L true
                                                      ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))))
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 40375)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p129))
                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                    (Transcendence.Arith.Scl.Rules.L true
                                                      ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)))
                                                    (nat_lit 8) (Transcendence.Arith.Scl.Pack.atomM _p126))
                                                  (nat_lit 31)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53125) (1 : ℝ))
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                          (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹⁻¹))
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 53125)
                                                          _p130)
                                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p128))
                                                        (Transcendence.Arith.Scl.Pack.concludeLE
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53125)
                                                            (1 : ℝ))
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                            (Transcendence.Arith.Scl.Rules.L true
                                                              (B p ^ (250 : ℕ))⁻¹⁻¹))
                                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 53125)
                                                            (Transcendence.Arith.Scl.Pack.atomP _p136))
                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹⁻¹)
                                                            (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomM _p135))
                                                          (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                  (B p ^ (250 : ℕ))⁻¹))
                                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53125)
                                                                  (1 : ℝ)))
                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                  (B p ^ (250 : ℕ))⁻¹)
                                                                (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomM _p134))
                                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                (nat_lit 53125)
                                                                (Transcendence.Arith.Scl.Pack.atomM _p136))
                                                              (Transcendence.Arith.Scl.Pack.concludeLE
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                    (B p ^ (250 : ℕ))⁻¹))
                                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 53125) (1 : ℝ)))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p140))
                                                                (Transcendence.Arith.Scl.Pack.negM
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 53125) (1 : ℝ))
                                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 53125)
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p141)))
                                                                (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 53125) (1 : ℝ))
                                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                                      (Transcendence.Arith.Scl.Rules.L true
                                                                        (B p ^ (250 : ℕ))))
                                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                      (nat_lit 53125)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p141))
                                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p139))
                                                                    (Transcendence.Arith.Scl.Pack.concludeLE
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 53125) (1 : ℝ))
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 16)
                                                                        (Transcendence.Arith.Scl.Rules.L true
                                                                          (B p ^ (250 : ℕ))))
                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                        (nat_lit 53125)
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p147))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                        (Transcendence.Arith.Scl.Rules.L true
                                                                          (B p ^ (250 : ℕ)))
                                                                        (nat_lit 16)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p146))
                                                                      (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Pack.sum
                                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 249)
                                                                          (Transcendence.Arith.Scl.Pack.ofLE
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 425) (1 : ℝ))
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 32)
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                (B p)))
                                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                              (nat_lit 425)
                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                _p147))
                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                              (nat_lit 32)
                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                _p145))
                                                                            (Transcendence.Arith.Scl.Pack.concludeLE
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 425) (1 : ℝ))
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 32)
                                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                                  (B p)))
                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                (nat_lit 425)
                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                  _p66))
                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                                  (B p))
                                                                                (nat_lit 32)
                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                  _p65))
                                                                              (nat_lit 0)
                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 425) (1 : ℝ))
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 32)
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      true ((10 : ℝ) ^ (4 : ℕ))))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (1 : ℝ) (nat_lit 425)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p66))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                    (nat_lit 32)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p64))
                                                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 425) (1 : ℝ))
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 32)
                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                        true ((10 : ℝ) ^ (4 : ℕ))))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                      (nat_lit 425)
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p71))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                        true ((10 : ℝ) ^ (4 : ℕ)))
                                                                                      (nat_lit 32)
                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                        _p69))
                                                                                    (nat_lit 0)
                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 425) (1 : ℝ))
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 32)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            true (nat_lit 10000)
                                                                                            (nat_lit 1)))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                          (1 : ℝ) (nat_lit 425)
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p71))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                          (nat_lit 32)
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p70))
                                                                                        (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 425) (1 : ℝ))
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 32)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              true (nat_lit 10000)
                                                                                              (nat_lit 1)))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                                            (nat_lit 425)
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p79))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              true (nat_lit 10000)
                                                                                              (nat_lit 1))
                                                                                            (nat_lit 32)
                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                              _p78))
                                                                                          (nat_lit 0)
                                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                                              (nat_lit 127)
                                                                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                (1 : ℝ)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 2)
                                                                                                  (nat_lit 1))
                                                                                                _p80
                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                  _p77)
                                                                                                (Transcendence.Arith.Scl.chainWW
                                                                                                  (1 : ℝ)
                                                                                                  (Transcendence.Arith.Scl.Rules.L
                                                                                                    true (2 : ℝ))
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 2)
                                                                                                    (nat_lit 1))
                                                                                                  (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                      true (2 : ℝ))
                                                                                                    (1 : ℝ)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                        true (2 : ℝ))
                                                                                                      (1 : ℝ) false
                                                                                                      (nat_lit 1)
                                                                                                      (nat_lit 0)
                                                                                                      Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                                                                                  (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 2)
                                                                                                      (nat_lit 1))
                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                      true (2 : ℝ))
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K2
                                                                                                      true)))))
                                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 297) (1 : ℝ))
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 32)
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 625)
                                                                                                    (nat_lit 1)))
                                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                  (1 : ℝ) (nat_lit 297)
                                                                                                  _p80)
                                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                  (nat_lit 32)
                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                    _p76))
                                                                                                (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 297)
                                                                                                    (1 : ℝ))
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 32)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 625)
                                                                                                      (nat_lit 1)))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                    (nat_lit 297)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                      _p86))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 625)
                                                                                                      (nat_lit 1))
                                                                                                    (nat_lit 32)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                      _p85))
                                                                                                  (nat_lit 3)
                                                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                                      (nat_lit 3)
                                                                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                          (nat_lit 297)
                                                                                                          (1 : ℝ))
                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                          (nat_lit 128)
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                            true
                                                                                                            (nat_lit 5)
                                                                                                            (nat_lit
                                                                                                              1)))
                                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                          (1 : ℝ)
                                                                                                          (nat_lit 297)
                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                            _p86))
                                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                          (nat_lit 128)
                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                            _p84))
                                                                                                        (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                            (nat_lit
                                                                                                              297)
                                                                                                            (1 : ℝ))
                                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                            (nat_lit
                                                                                                              128)
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                              true
                                                                                                              (nat_lit
                                                                                                                5)
                                                                                                              (nat_lit
                                                                                                                1)))
                                                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                            (nat_lit
                                                                                                              297)
                                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                                              _p92))
                                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                              true
                                                                                                              (nat_lit
                                                                                                                5)
                                                                                                              (nat_lit
                                                                                                                1))
                                                                                                            (nat_lit
                                                                                                              128)
                                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                                              _p90))
                                                                                                          (nat_lit 1)
                                                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                                                              (nat_lit
                                                                                                                593)
                                                                                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                                (1 : ℝ)
                                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                                  true
                                                                                                                  (2 :
                                                                                                                    ℝ))
                                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                  _p92)
                                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                  _p91)
                                                                                                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                                  (Transcendence.Arith.Scl.Rules.L
                                                                                                                    true
                                                                                                                    (2 :
                                                                                                                      ℝ))
                                                                                                                  (1 :
                                                                                                                    ℝ)
                                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                      true
                                                                                                                      (2 :
                                                                                                                        ℝ))
                                                                                                                    (1 :
                                                                                                                      ℝ)
                                                                                                                    false
                                                                                                                    (nat_lit
                                                                                                                      1)
                                                                                                                    (nat_lit
                                                                                                                      0)
                                                                                                                    Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                (nat_lit
                                                                                                                  594)
                                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                                  true
                                                                                                                  (2 :
                                                                                                                    ℝ)))
                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                (nat_lit
                                                                                                                  256)
                                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                  true
                                                                                                                  (nat_lit
                                                                                                                    5)
                                                                                                                  (nat_lit
                                                                                                                    1)))
                                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                                  true
                                                                                                                  (2 :
                                                                                                                    ℝ))
                                                                                                                (nat_lit
                                                                                                                  594)
                                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                  _p91))
                                                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                (nat_lit
                                                                                                                  256)
                                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                  _p90))
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                                                  true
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
                                                                                                                    true)).1))
                                                                                                          (Eq.refl
                                                                                                            true))))
                                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                                      (nat_lit 127)
                                                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                          (nat_lit 4)
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                            true
                                                                                                            (nat_lit 5)
                                                                                                            (nat_lit
                                                                                                              1)))
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                          true
                                                                                                          (nat_lit 625)
                                                                                                          (nat_lit 1))
                                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                            true
                                                                                                            (nat_lit 5)
                                                                                                            (nat_lit 1))
                                                                                                          (nat_lit 4)
                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                            _p84))
                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                          _p85)
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.Kpower
                                                                                                          true
                                                                                                          (nat_lit 625)
                                                                                                          (nat_lit 4)
                                                                                                          (nat_lit 5)
                                                                                                          (Eq.refl
                                                                                                            true)))))
                                                                                                  (Eq.refl true)))
                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                (nat_lit 31)
                                                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                  (Transcendence.Arith.Scl.RealTerm.add
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 4)
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        true (nat_lit 2)
                                                                                                        (nat_lit 1)))
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 625)
                                                                                                      (nat_lit 1)))
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 10000)
                                                                                                    (nat_lit 1))
                                                                                                  (Transcendence.Arith.Scl.Pack.addM
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 4)
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        true (nat_lit 2)
                                                                                                        (nat_lit 1)))
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 625)
                                                                                                      (nat_lit 1))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        true (nat_lit 2)
                                                                                                        (nat_lit 1))
                                                                                                      (nat_lit 4)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                        _p77))
                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                      _p76))
                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                    _p78)
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct
                                                                                                    true (nat_lit 10000)
                                                                                                    (nat_lit 4)
                                                                                                    (nat_lit 2)
                                                                                                    (nat_lit 625)
                                                                                                    (Eq.refl true)
                                                                                                    (Eq.refl true))))))
                                                                                          (Eq.refl true)))
                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                        (nat_lit 31)
                                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            true (nat_lit 10000)
                                                                                            (nat_lit 1))
                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                            true ((10 : ℝ) ^ (4 : ℕ)))
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p70)
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p69)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.liftUnit
                                                                                            true ((10 : ℝ) ^ (4 : ℕ))
                                                                                            false (nat_lit 10000)
                                                                                            (nat_lit 1)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                              (10 : ℝ) (4 : ℕ)
                                                                                              (nat_lit 10) (nat_lit 1)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                (nat_lit 10)))))))
                                                                                    (Eq.refl true)))
                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                  (nat_lit 31)
                                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      true ((10 : ℝ) ^ (4 : ℕ)))
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      true (B p))
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p64)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p65)
                                                                                    (Transcendence.Arith.Scl.liftLe true
                                                                                      ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                                                                      (B_ge p)
                                                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                                        ((10 : ℝ) ^ (4 : ℕ))
                                                                                        (Transcendence.Arith.Scl.Pack.zeroP
                                                                                          (Transcendence.Arith.Scl.Pack.envOf
                                                                                            _p94))
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p95)
                                                                                        (nat_lit 0)
                                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                            (nat_lit 9999)
                                                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                                                              (1 : ℝ)
                                                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                                                (Transcendence.Arith.Scl.Pack.envOf
                                                                                                  _p94))
                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                _p96)
                                                                                              Transcendence.Arith.Scl.Rules.one_rule))
                                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                              (nat_lit 10000) (1 : ℝ))
                                                                                            ((10 : ℝ) ^ (4 : ℕ))
                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                              (1 : ℝ) (nat_lit 10000)
                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                _p96))
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p95)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                              ((10 : ℝ) ^ (4 : ℕ))
                                                                                              (1 : ℝ) false
                                                                                              (nat_lit 10000)
                                                                                              (nat_lit 0)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                                (10 : ℝ) (4 : ℕ)
                                                                                                (nat_lit 10) (nat_lit 1)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                  (nat_lit 10))))))
                                                                                        (Eq.refl true))))))
                                                                              (Eq.refl true))))
                                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 250)
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                (B p)))
                                                                            (Transcendence.Arith.Scl.Rules.L true
                                                                              (B p ^ (250 : ℕ)))
                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                (B p))
                                                                              (nat_lit 250)
                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                _p145))
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p146)
                                                                            (Transcendence.Arith.Scl.Rules.npowLit true
                                                                                    (B p) (250 : ℕ)
                                                                                    (Eq.refl true)).2.2.1)))
                                                                      (Eq.refl true)))
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                                                    (Transcendence.Arith.Scl.Pack.ofEq
                                                                      (Transcendence.Arith.Scl.Rules.L true
                                                                        (B p ^ (250 : ℕ))⁻¹)
                                                                      (Transcendence.Arith.Scl.RealTerm.neg
                                                                        (Transcendence.Arith.Scl.Rules.L true
                                                                          (B p ^ (250 : ℕ))))
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p140)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p139)
                                                                      (Transcendence.Arith.Scl.Rules.inv_rules true
                                                                          (B p ^ (250 : ℕ))).1)))
                                                                (Eq.refl true)))
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                    (B p ^ (250 : ℕ))⁻¹))
                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                  (B p ^ (250 : ℕ))⁻¹⁻¹)
                                                                (Transcendence.Arith.Scl.Pack.negM
                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                    (B p ^ (250 : ℕ))⁻¹)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p134))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p135)
                                                                (Transcendence.Arith.Scl.Rules.inv_rules true
                                                                    (B p ^ (250 : ℕ))⁻¹).1)))
                                                          (Eq.refl true))))
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                                        (Transcendence.Arith.Scl.Pack.ofLE
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 27625)
                                                            (1 : ℝ))
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))))
                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 27625)
                                                            _p130)
                                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                                            (Transcendence.Arith.Scl.Pack.atomP _p127))
                                                          (Transcendence.Arith.Scl.Pack.concludeLE
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 27625)
                                                              (1 : ℝ))
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))))
                                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 27625)
                                                              (Transcendence.Arith.Scl.Pack.atomP _p153))
                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ)))
                                                              (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomM _p152))
                                                            (nat_lit 1)
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 129)
                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425)
                                                                    (1 : ℝ))
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                                    (Transcendence.Arith.Scl.Rules.L true (B p)))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 425)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p153))
                                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p151))
                                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 425) (1 : ℝ))
                                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                                      (Transcendence.Arith.Scl.Rules.L true (B p)))
                                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425)
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p66))
                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                      (Transcendence.Arith.Scl.Rules.L true (B p))
                                                                      (nat_lit 32)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 425) (1 : ℝ))
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 32)
                                                                          (Transcendence.Arith.Scl.Rules.L true
                                                                            ((10 : ℝ) ^ (4 : ℕ))))
                                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                          (nat_lit 425)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p66))
                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                          (nat_lit 32)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p64))
                                                                        (Transcendence.Arith.Scl.Pack.concludeLE
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 425) (1 : ℝ))
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 32)
                                                                            (Transcendence.Arith.Scl.Rules.L true
                                                                              ((10 : ℝ) ^ (4 : ℕ))))
                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                            (nat_lit 425)
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p71))
                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                            (Transcendence.Arith.Scl.Rules.L true
                                                                              ((10 : ℝ) ^ (4 : ℕ)))
                                                                            (nat_lit 32)
                                                                            (Transcendence.Arith.Scl.Pack.atomM _p69))
                                                                          (nat_lit 0)
                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 425) (1 : ℝ))
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 32)
                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                  true (nat_lit 10000) (nat_lit 1)))
                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                (1 : ℝ) (nat_lit 425)
                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                  _p71))
                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                (nat_lit 32)
                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                  _p70))
                                                                              (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 425) (1 : ℝ))
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 32)
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                    true (nat_lit 10000) (nat_lit 1)))
                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                  (nat_lit 425)
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p79))
                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                    true (nat_lit 10000) (nat_lit 1))
                                                                                  (nat_lit 32)
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p78))
                                                                                (nat_lit 0)
                                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                                  (Transcendence.Arith.Scl.Pack.mul
                                                                                    (nat_lit 127)
                                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                                      (1 : ℝ)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                        true (nat_lit 2) (nat_lit 1))
                                                                                      _p80
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p77)
                                                                                      (Transcendence.Arith.Scl.chainWW
                                                                                        (1 : ℝ)
                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                          true (2 : ℝ))
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                          true (nat_lit 2) (nat_lit 1))
                                                                                        (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                            true (2 : ℝ))
                                                                                          (1 : ℝ)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                            (Transcendence.Arith.Scl.Rules.L
                                                                                              true (2 : ℝ))
                                                                                            (1 : ℝ) false (nat_lit 1)
                                                                                            (nat_lit 0)
                                                                                            Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                                                                        (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            true (nat_lit 2)
                                                                                            (nat_lit 1))
                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                            true (2 : ℝ))
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K2
                                                                                            true)))))
                                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                        (nat_lit 297) (1 : ℝ))
                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                        (nat_lit 32)
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                          true (nat_lit 625)
                                                                                          (nat_lit 1)))
                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                        (1 : ℝ) (nat_lit 297) _p80)
                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                        (nat_lit 32)
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p76))
                                                                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 297) (1 : ℝ))
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 32)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            true (nat_lit 625)
                                                                                            (nat_lit 1)))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                          (nat_lit 297)
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p86))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            true (nat_lit 625)
                                                                                            (nat_lit 1))
                                                                                          (nat_lit 32)
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p85))
                                                                                        (nat_lit 3)
                                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                            (nat_lit 3)
                                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 297) (1 : ℝ))
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 128)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 5)
                                                                                                  (nat_lit 1)))
                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                (1 : ℝ) (nat_lit 297)
                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                  _p86))
                                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                (nat_lit 128)
                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                  _p84))
                                                                                              (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 297) (1 : ℝ))
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 128)
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 5)
                                                                                                    (nat_lit 1)))
                                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                  (nat_lit 297)
                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                    _p92))
                                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 5)
                                                                                                    (nat_lit 1))
                                                                                                  (nat_lit 128)
                                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                                    _p90))
                                                                                                (nat_lit 1)
                                                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                                                  (Transcendence.Arith.Scl.Pack.mul
                                                                                                    (nat_lit 593)
                                                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                      (1 : ℝ)
                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                        true (2 : ℝ))
                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                        _p92)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                        _p91)
                                                                                                      (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                          true (2 : ℝ))
                                                                                                        (1 : ℝ)
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                                            true
                                                                                                            (2 : ℝ))
                                                                                                          (1 : ℝ) false
                                                                                                          (nat_lit 1)
                                                                                                          (nat_lit 0)
                                                                                                          Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 594)
                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                        true (2 : ℝ)))
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 256)
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        true (nat_lit 5)
                                                                                                        (nat_lit 1)))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                        true (2 : ℝ))
                                                                                                      (nat_lit 594)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                        _p91))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                      (nat_lit 256)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                        _p90))
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                                        true (nat_lit 5)
                                                                                                        (nat_lit 256)
                                                                                                        (nat_lit 594)
                                                                                                        (nat_lit 595)
                                                                                                        (Eq.refl true)
                                                                                                        (Eq.refl
                                                                                                          true)).1))
                                                                                                (Eq.refl true))))
                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                            (nat_lit 127)
                                                                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 4)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 5)
                                                                                                  (nat_lit 1)))
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                true (nat_lit 625)
                                                                                                (nat_lit 1))
                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 5)
                                                                                                  (nat_lit 1))
                                                                                                (nat_lit 4)
                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                  _p84))
                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                _p85)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.Kpower
                                                                                                true (nat_lit 625)
                                                                                                (nat_lit 4) (nat_lit 5)
                                                                                                (Eq.refl true)))))
                                                                                        (Eq.refl true)))
                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                      (nat_lit 31)
                                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                        (Transcendence.Arith.Scl.RealTerm.add
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 4)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              true (nat_lit 2)
                                                                                              (nat_lit 1)))
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            true (nat_lit 625)
                                                                                            (nat_lit 1)))
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                          true (nat_lit 10000)
                                                                                          (nat_lit 1))
                                                                                        (Transcendence.Arith.Scl.Pack.addM
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 4)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              true (nat_lit 2)
                                                                                              (nat_lit 1)))
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            true (nat_lit 625)
                                                                                            (nat_lit 1))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              true (nat_lit 2)
                                                                                              (nat_lit 1))
                                                                                            (nat_lit 4)
                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                              _p77))
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p76))
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p78)
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.Kproduct
                                                                                          true (nat_lit 10000)
                                                                                          (nat_lit 4) (nat_lit 2)
                                                                                          (nat_lit 625) (Eq.refl true)
                                                                                          (Eq.refl true))))))
                                                                                (Eq.refl true)))
                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                              (nat_lit 31)
                                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                  true (nat_lit 10000) (nat_lit 1))
                                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                                  ((10 : ℝ) ^ (4 : ℕ)))
                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                  _p70)
                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                  _p69)
                                                                                (Transcendence.Arith.Scl.Rules.Scale.liftUnit
                                                                                  true ((10 : ℝ) ^ (4 : ℕ)) false
                                                                                  (nat_lit 10000) (nat_lit 1)
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                    (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                                                    (nat_lit 1)
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                      (nat_lit 10)))))))
                                                                          (Eq.refl true)))
                                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                                        (Transcendence.Arith.Scl.Pack.ofLE
                                                                          (Transcendence.Arith.Scl.Rules.L true
                                                                            ((10 : ℝ) ^ (4 : ℕ)))
                                                                          (Transcendence.Arith.Scl.Rules.L true (B p))
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p64)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p65)
                                                                          (Transcendence.Arith.Scl.liftLe true
                                                                            ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                                                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                                              ((10 : ℝ) ^ (4 : ℕ))
                                                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                                                (Transcendence.Arith.Scl.Pack.envOf
                                                                                  _p94))
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p95)
                                                                              (nat_lit 0)
                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                  (nat_lit 9999)
                                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                                    (1 : ℝ)
                                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                                      (Transcendence.Arith.Scl.Pack.envOf
                                                                                        _p94))
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p96)
                                                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 10000) (1 : ℝ))
                                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (1 : ℝ) (nat_lit 10000)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p96))
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p95)
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                    ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                                                                    (nat_lit 10000) (nat_lit 0)
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                      (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                                                      (nat_lit 1)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                        (nat_lit 10))))))
                                                                              (Eq.refl true))))))
                                                                    (Eq.refl true))))
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130)
                                                                    (Transcendence.Arith.Scl.Rules.L true (B p)))
                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                    (B p ^ (130 : ℕ)))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                    (Transcendence.Arith.Scl.Rules.L true (B p))
                                                                    (nat_lit 130)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p151))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p152)
                                                                  (Transcendence.Arith.Scl.Rules.npowLit true (B p)
                                                                          (130 : ℕ) (Eq.refl true)).2.2.1)))
                                                            (Eq.refl true))))
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                          (Transcendence.Arith.Scl.RealTerm.add
                                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹⁻¹)
                                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))))
                                                          (Transcendence.Arith.Scl.Rules.L true
                                                            ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)))
                                                          (Transcendence.Arith.Scl.Pack.addM
                                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹⁻¹)
                                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ)))
                                                            (Transcendence.Arith.Scl.Pack.atomM _p128)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p127))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p126)
                                                          ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                                                    (B p ^ (250 : ℕ))⁻¹⁻¹
                                                                                    (B p ^
                                                                                      (130 : ℕ))).2.2.2.2.2.2.2.2.2.2.1
                                                            ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                                  (B p ^ (250 : ℕ))⁻¹⁻¹ (B p ^ (130 : ℕ))).1
                                                              ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                                      (B p ^ (250 : ℕ))⁻¹).2.1
                                                                ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                                        (B p ^ (250 : ℕ))).2.1
                                                                  ((Transcendence.Arith.Scl.Rules.npowLit true (B p)
                                                                          (250 : ℕ) (Eq.refl true)).2.1
                                                                    (Transcendence.Arith.Scl.chainSW
                                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                                      ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                        ((10 : ℝ) ^ (4 : ℕ))
                                                                        (Transcendence.Arith.Scl.Pack.zeroP
                                                                          (Transcendence.Arith.Scl.Pack.envOf _p94))
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p95)
                                                                        (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                            (nat_lit 9999)
                                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                                              (1 : ℝ)
                                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                                (Transcendence.Arith.Scl.Pack.envOf
                                                                                  _p94))
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p96)
                                                                              Transcendence.Arith.Scl.Rules.one_rule))
                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 10000) (1 : ℝ))
                                                                            ((10 : ℝ) ^ (4 : ℕ))
                                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                              (nat_lit 10000)
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p96))
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p95)
                                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                              ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                                                              (nat_lit 10000) (nat_lit 0)
                                                                              (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                                                (nat_lit 1)
                                                                                (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                  (nat_lit 10))))))
                                                                        (Eq.refl true))
                                                                      (B_ge p)))))
                                                              ((Transcendence.Arith.Scl.Rules.npowLit true (B p)
                                                                      (130 : ℕ) (Eq.refl true)).2.1
                                                                (Transcendence.Arith.Scl.chainSW
                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                  ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                    ((10 : ℝ) ^ (4 : ℕ))
                                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p94))
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p95)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                                            (Transcendence.Arith.Scl.Pack.envOf _p94))
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p96)
                                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 10000) (1 : ℝ))
                                                                        ((10 : ℝ) ^ (4 : ℕ))
                                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                          (nat_lit 10000)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p96))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p95)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                          ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                                                          (nat_lit 10000) (nat_lit 0)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                            (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                            (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                              (nat_lit 10))))))
                                                                    (Eq.refl true))
                                                                  (B_ge p)))))))))
                                                  (Eq.refl true))))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                                                  (Transcendence.Arith.Scl.Rules.L true
                                                    ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))))
                                                (Transcendence.Arith.Scl.RealTerm.add
                                                  ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                  (Transcendence.Arith.Scl.Rules.L true
                                                    ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)))
                                                  (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p118))
                                                (Transcendence.Arith.Scl.Pack.addP
                                                  (Transcendence.Arith.Scl.Pack.atomP _p119)
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p121))
                                                ((Transcendence.Arith.Scl.Rules.log_rules true
                                                        ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))).2.1
                                                  ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (250 : ℕ))⁻¹⁻¹
                                                                (B p ^ (130 : ℕ))).2.2.2.2.1
                                                    ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                                (B p ^ (250 : ℕ))⁻¹).2.2.2.1
                                                      ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                                  (B p ^ (250 : ℕ))).2.2.2.1
                                                        (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (250 : ℕ)
                                                            (Transcendence.Arith.Scl.Rules.powEven (nat_lit 125))).1))
                                                    (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (130 : ℕ)
                                                        (Transcendence.Arith.Scl.Rules.powEven (nat_lit 65))).1)))))
                                          (Eq.refl true))))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                        ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)))
                                      ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                      (Transcendence.Arith.Scl.Pack.scaleM ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))
                                        (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p113))
                                      (Transcendence.Arith.Scl.Pack.atomP _p112)
                                      (Transcendence.Arith.Scl.Monomial.Proof.dist (B p ^ (250 : ℕ))⁻¹⁻¹
                                        ((2 : ℝ) * B p ^ (130 : ℕ))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (130 : ℕ)))
                                        ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                          ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.join
                                          ((B p ^ (250 : ℕ))⁻¹⁻¹ * ((2 : ℝ) * B p ^ (130 : ℕ)))
                                          ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                          ((2 : ℝ) * B p ^ (130 : ℕ) * ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.merge (B p ^ (250 : ℕ))⁻¹⁻¹
                                            ((2 : ℝ) * B p ^ (130 : ℕ)) ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                            ((2 : ℝ) * B p ^ (130 : ℕ) * (1 : ℝ))
                                            ((2 : ℝ) * B p ^ (130 : ℕ) * ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single (B p ^ (250 : ℕ))⁻¹⁻¹)
                                            (Transcendence.Arith.Scl.Monomial.Proof.single ((2 : ℝ) * B p ^ (130 : ℕ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.takeR ((2 : ℝ) * B p ^ (130 : ℕ))
                                              ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ)) (1 : ℝ)
                                              ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.right
                                                ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ)))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.merge ((2 : ℝ) * B p ^ (130 : ℕ))
                                            (B p ^ (250 : ℕ))⁻¹⁻¹ ((2 : ℝ) * B p ^ (130 : ℕ) * (1 : ℝ))
                                            ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                            ((2 : ℝ) * B p ^ (130 : ℕ) * ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single ((2 : ℝ) * B p ^ (130 : ℕ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single (B p ^ (250 : ℕ))⁻¹⁻¹)
                                            (Transcendence.Arith.Scl.Monomial.Proof.takeL ((2 : ℝ) * B p ^ (130 : ℕ))
                                              (1 : ℝ) ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                              ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.left
                                                ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.scale (B p ^ (250 : ℕ))⁻¹⁻¹ (nat_lit 2)
                                          (B p ^ (130 : ℕ)) ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))
                                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                            ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))))
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((2 : ℝ) * B p ^ (130 : ℕ))
                                          (B p ^ (130 : ℕ)) false (nat_lit 2) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (130 : ℕ)) false
                                            (nat_lit 2) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                  (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ))
                                  ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                  ((Transcendence.Arith.Scl.Rules.max_rules
                                            ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ)).2.2.2
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((2 : ℝ) * B p ^ (130 : ℕ))
                                                  (B p ^ (250 : ℕ))⁻¹⁻¹).2.2.2.2.1
                                      (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                        ((2 : ℝ) * B p ^ (130 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p155))
                                        _p158 (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                              (B p ^ (130 : ℕ))
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p155))
                                              _p159
                                              (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (130 : ℕ)
                                                  (Transcendence.Arith.Scl.Rules.powEven (nat_lit 65))).1))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (130 : ℕ)))
                                            ((2 : ℝ) * B p ^ (130 : ℕ))
                                            (Transcendence.Arith.Scl.Pack.scaleM (B p ^ (130 : ℕ)) (nat_lit 2)
                                              (Transcendence.Arith.Scl.Pack.atomM _p156))
                                            (Transcendence.Arith.Scl.Pack.atomP _p157)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear ((2 : ℝ) * B p ^ (130 : ℕ))
                                              (B p ^ (130 : ℕ)) false (nat_lit 2) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (130 : ℕ)) false
                                                (nat_lit 2) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))
                                        (Eq.refl true))
                                      ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))⁻¹).2.2.2.1
                                        ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))).2.2.2.1
                                          (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (250 : ℕ)
                                              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 125))).1)))))))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 659406846)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p105)) _p108
                                Transcendence.Arith.Scl.Rules.one_rule)))
                          (Eq.refl true))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 657)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p17))
                (Transcendence.Arith.Scl.Pack.atomP _p161) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 657)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p161) _p34
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 381)
                  (Transcendence.Arith.Scl.Pack.atomM _p27))
                (Transcendence.Arith.Scl.Pack.atomP _p28)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (381 : ℕ) (Eq.refl true)).2.2.1))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹))
                (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomM _p22)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))⁻¹).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 130) _p162)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (130 : ℕ) (Eq.refl true)).2.2.1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomP _p19))
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))).1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 191)
                (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p163 _p164
                  (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (Transcendence.Arith.Scl.Rules.L true (B p)))
                  (Transcendence.Arith.Scl.Pack.atomM _p19) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 250) _p162)
                  (Transcendence.Arith.Scl.Rules.npowLit true (B p) (250 : ℕ) (Eq.refl true)).2.2.1))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p30)
                (Transcendence.Arith.Scl.Pack.atomP _p18)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p20))
                  (Transcendence.Arith.Scl.Pack.atomM _p29))
                (Transcendence.Arith.Scl.Pack.atomP _p30)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p26))
                (Transcendence.Arith.Scl.Pack.atomP _p29)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p163)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p26))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1)
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p18) _p162
                  (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p94))
                      (Transcendence.Arith.Scl.Pack.atomM _p95) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p94))
                            (Transcendence.Arith.Scl.Pack.atomP _p96) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                            (Transcendence.Arith.Scl.Pack.atomM _p96))
                          (Transcendence.Arith.Scl.Pack.atomP _p95)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                      (Eq.refl true))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (B p ^ (381 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true
                  (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p28) (Transcendence.Arith.Scl.Pack.atomP _p160)
                (Transcendence.Arith.Scl.liftLt true (B p ^ (381 : ℕ))
                  (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                  (Transcendence.Arith.Scl.Asym.realNLe
                    (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ) (B p ^ (381 : ℕ)) h)
                  ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (381 : ℕ) (Eq.refl true)).2.1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p94))
                        (Transcendence.Arith.Scl.Pack.atomM _p95) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p94))
                              (Transcendence.Arith.Scl.Pack.atomP _p96) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                              (Transcendence.Arith.Scl.Pack.atomM _p96))
                            (Transcendence.Arith.Scl.Pack.atomP _p95)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                              (nat_lit 10000) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                        (Eq.refl true))
                      (B_ge p))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * B p ^ (130 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.atomM _p24)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p21) _p164)
                ((Transcendence.Arith.Scl.Rules.Scale.lift true ((2 : ℝ) * B p ^ (130 : ℕ)) (B p ^ (130 : ℕ)) false
                      (nat_lit 2) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (130 : ℕ)) false (nat_lit 2) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))
                      (Eq.refl true)).1
                  ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (130 : ℕ) (Eq.refl true)).2.1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p94))
                        (Transcendence.Arith.Scl.Pack.atomM _p95) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p94))
                              (Transcendence.Arith.Scl.Pack.atomP _p96) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                              (Transcendence.Arith.Scl.Pack.atomM _p96))
                            (Transcendence.Arith.Scl.Pack.atomP _p95)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                              (nat_lit 10000) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                        (Eq.refl true))
                      (B_ge p)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ)))
                (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹))
                (Transcendence.Arith.Scl.Pack.atomM _p31) (Transcendence.Arith.Scl.Pack.atomP _p25)
                (Transcendence.Arith.Scl.Rules.compareEq true
                  (max ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹) (0 : ℝ))
                  ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                  ((Transcendence.Arith.Scl.Rules.max_rules ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹)
                            (0 : ℝ)).2.2.2
                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((2 : ℝ) * B p ^ (130 : ℕ))
                                  (B p ^ (250 : ℕ))⁻¹⁻¹).2.2.2.2.1
                      (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                        ((2 : ℝ) * B p ^ (130 : ℕ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p155)) _p158
                        (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (B p ^ (130 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p155)) _p159
                              (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (130 : ℕ)
                                  (Transcendence.Arith.Scl.Rules.powEven (nat_lit 65))).1))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (130 : ℕ)))
                            ((2 : ℝ) * B p ^ (130 : ℕ))
                            (Transcendence.Arith.Scl.Pack.scaleM (B p ^ (130 : ℕ)) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p156))
                            (Transcendence.Arith.Scl.Pack.atomP _p157)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((2 : ℝ) * B p ^ (130 : ℕ)) (B p ^ (130 : ℕ))
                              false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (130 : ℕ)) false (nat_lit 2)
                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))
                        (Eq.refl true))
                      ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))⁻¹).2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))).2.2.2.1
                          (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (250 : ℕ)
                              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 125))).1)))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * B p ^ (130 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹⁻¹))
                  (Transcendence.Arith.Scl.Pack.atomM _p25)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p24)
                    (Transcendence.Arith.Scl.Pack.atomP _p23))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true ((2 : ℝ) * B p ^ (130 : ℕ))
                                            (B p ^ (250 : ℕ))⁻¹⁻¹).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((2 : ℝ) * B p ^ (130 : ℕ)) (B p ^ (250 : ℕ))⁻¹⁻¹).1
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((2 : ℝ) * B p ^ (130 : ℕ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p155)) _p158
                        (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (B p ^ (130 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p155)) _p159
                              ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (130 : ℕ) (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p94))
                                    (Transcendence.Arith.Scl.Pack.atomM _p95) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p94))
                                          (Transcendence.Arith.Scl.Pack.atomP _p96)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                        ((10 : ℝ) ^ (4 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p96))
                                        (Transcendence.Arith.Scl.Pack.atomP _p95)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                          (nat_lit 10000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (B_ge p)))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (130 : ℕ)))
                            ((2 : ℝ) * B p ^ (130 : ℕ))
                            (Transcendence.Arith.Scl.Pack.scaleM (B p ^ (130 : ℕ)) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p156))
                            (Transcendence.Arith.Scl.Pack.atomP _p157)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((2 : ℝ) * B p ^ (130 : ℕ)) (B p ^ (130 : ℕ))
                              false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (130 : ℕ)) false (nat_lit 2)
                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))
                        (Eq.refl true))
                      ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))⁻¹).2.1
                        ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))).2.1
                          ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (250 : ℕ) (Eq.refl true)).2.1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                              (B p)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p94))
                                (Transcendence.Arith.Scl.Pack.atomM _p95) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p94))
                                      (Transcendence.Arith.Scl.Pack.atomP _p96) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p96))
                                    (Transcendence.Arith.Scl.Pack.atomP _p95)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                      (nat_lit 10000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                (Eq.refl true))
                              (B_ge p)))))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true
                    (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p160)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p32)
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p34))
                  (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 1)
                    (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                    (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p167))
                      (Transcendence.Arith.Scl.Pack.atomM _p170) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                          (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p167))
                          (Transcendence.Arith.Scl.Pack.atomP _p169)
                          (Transcendence.Arith.Scl.Rules.nat_rules
                              ⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊).1)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(3 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p167))
                            (Transcendence.Arith.Scl.Pack.atomP _p168)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              (↑(3 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p171))
                              (Transcendence.Arith.Scl.Pack.atomM _p172) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p171))
                                    (Transcendence.Arith.Scl.Pack.atomP _p173) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (1 : ℝ)) (↑(3 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 3)
                                    (Transcendence.Arith.Scl.Pack.atomM _p173))
                                  (Transcendence.Arith.Scl.Pack.atomP _p172)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(3 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 3)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (3 : ℕ)))))
                              (Eq.refl true)))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.add
                              (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ) (↑(3 : ℕ) : ℝ))
                            (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                            (Transcendence.Arith.Scl.Pack.addM (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                              (↑(3 : ℕ) : ℝ) (Transcendence.Arith.Scl.Pack.atomM _p169)
                              (Transcendence.Arith.Scl.Pack.atomM _p168))
                            (Transcendence.Arith.Scl.Pack.atomP _p170)
                            (Transcendence.Arith.Scl.Rules.nat_add ⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊
                              (3 : ℕ)))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.Pack.concludeLE
                      (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                        (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomP _p179)
                      (Transcendence.Arith.Scl.Pack.scaleM (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                        (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p178))
                      (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofEq
                          (↑(⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ + (3 : ℕ)) : ℝ)
                          (Transcendence.Arith.Scl.RealTerm.add
                            (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ) (↑(3 : ℕ) : ℝ))
                          (Transcendence.Arith.Scl.Pack.atomM _p179)
                          (Transcendence.Arith.Scl.Pack.addP _p180 (Transcendence.Arith.Scl.Pack.atomP _p177))
                          (Transcendence.Arith.Scl.Rules.nat_add ⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊
                            (3 : ℕ)))
                        (Transcendence.Arith.Scl.Pack.ofLE (↑(3 : ℕ) : ℝ)
                          (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                          (Transcendence.Arith.Scl.Pack.atomM _p177) _p180
                          (Transcendence.Arith.Scl.Pack.concludeLE (↑(3 : ℕ) : ℝ)
                            (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                            (Transcendence.Arith.Scl.Pack.atomP _p184) (Transcendence.Arith.Scl.Pack.atomM _p185)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLE (↑(3 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (1 : ℝ))
                                (Transcendence.Arith.Scl.Pack.atomM _p184)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p187)
                                (Transcendence.Arith.Scl.RealTerm.eqLe (↑(3 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (1 : ℝ))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(3 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 3)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (3 : ℕ)))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLT
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 659406848) (1 : ℝ))
                                  (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 659406848)
                                    (Transcendence.Arith.Scl.Pack.atomM _p186))
                                  (Transcendence.Arith.Scl.Pack.atomP _p185)
                                  (Transcendence.Arith.Scl.chainSW
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 659406848) (1 : ℝ))
                                    ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                    (↑⌈(2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹⌉₊ : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 659406848) (1 : ℝ))
                                      ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 659406848)
                                        (Transcendence.Arith.Scl.Pack.atomP _p114))
                                      (Transcendence.Arith.Scl.Pack.atomM _p112) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                          (Transcendence.Arith.Scl.Pack.ofLT
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 329703424) (1 : ℝ))
                                            ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 329703424)
                                              (Transcendence.Arith.Scl.Pack.atomM _p114))
                                            (Transcendence.Arith.Scl.Pack.atomP _p113)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 329703424) (1 : ℝ))
                                              ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 329703424) _p121)
                                              (Transcendence.Arith.Scl.Pack.atomM _p119) (nat_lit 7)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40375) (1 : ℝ))
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                                      (Transcendence.Arith.Scl.Rules.L true
                                                        ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))))
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 40375)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p120))
                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 8)
                                                      (Transcendence.Arith.Scl.Pack.atomP _p118))
                                                    (Transcendence.Arith.Scl.Pack.concludeLE
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40375) (1 : ℝ))
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                                        (Transcendence.Arith.Scl.Rules.L true
                                                          ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))))
                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 40375)
                                                        (Transcendence.Arith.Scl.Pack.atomP _p129))
                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                        (Transcendence.Arith.Scl.Rules.L true
                                                          ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)))
                                                        (nat_lit 8) (Transcendence.Arith.Scl.Pack.atomM _p126))
                                                      (nat_lit 31)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                                          (Transcendence.Arith.Scl.Pack.ofLE
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53125)
                                                              (1 : ℝ))
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                (B p ^ (250 : ℕ))⁻¹⁻¹))
                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 53125)
                                                              _p130)
                                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                                              (Transcendence.Arith.Scl.Pack.atomP _p128))
                                                            (Transcendence.Arith.Scl.Pack.concludeLE
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53125)
                                                                (1 : ℝ))
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                  (B p ^ (250 : ℕ))⁻¹⁻¹))
                                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 53125)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p136))
                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                  (B p ^ (250 : ℕ))⁻¹⁻¹)
                                                                (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomM _p135))
                                                              (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                                    (Transcendence.Arith.Scl.Rules.L true
                                                                      (B p ^ (250 : ℕ))⁻¹))
                                                                  (Transcendence.Arith.Scl.RealTerm.neg
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 53125) (1 : ℝ)))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                    (Transcendence.Arith.Scl.Rules.L true
                                                                      (B p ^ (250 : ℕ))⁻¹)
                                                                    (nat_lit 16)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p134))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 53125)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p136))
                                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                                      (Transcendence.Arith.Scl.Rules.L true
                                                                        (B p ^ (250 : ℕ))⁻¹))
                                                                    (Transcendence.Arith.Scl.RealTerm.neg
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 53125) (1 : ℝ)))
                                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p140))
                                                                    (Transcendence.Arith.Scl.Pack.negM
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 53125) (1 : ℝ))
                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                        (nat_lit 53125)
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p141)))
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 53125) (1 : ℝ))
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 16)
                                                                          (Transcendence.Arith.Scl.Rules.L true
                                                                            (B p ^ (250 : ℕ))))
                                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                          (nat_lit 53125)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p141))
                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                          (nat_lit 16)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p139))
                                                                        (Transcendence.Arith.Scl.Pack.concludeLE
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 53125) (1 : ℝ))
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 16)
                                                                            (Transcendence.Arith.Scl.Rules.L true
                                                                              (B p ^ (250 : ℕ))))
                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                            (nat_lit 53125)
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p147))
                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                            (Transcendence.Arith.Scl.Rules.L true
                                                                              (B p ^ (250 : ℕ)))
                                                                            (nat_lit 16)
                                                                            (Transcendence.Arith.Scl.Pack.atomM _p146))
                                                                          (nat_lit 1)
                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                              (nat_lit 249)
                                                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 425) (1 : ℝ))
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 32)
                                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                                    (B p)))
                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                  (1 : ℝ) (nat_lit 425)
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p147))
                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                  (nat_lit 32)
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p145))
                                                                                (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 425) (1 : ℝ))
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 32)
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      true (B p)))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                    (nat_lit 425)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p66))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      true (B p))
                                                                                    (nat_lit 32)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p65))
                                                                                  (nat_lit 0)
                                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                        (nat_lit 425) (1 : ℝ))
                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                        (nat_lit 32)
                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                          true ((10 : ℝ) ^ (4 : ℕ))))
                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                        (1 : ℝ) (nat_lit 425)
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p66))
                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                        (nat_lit 32)
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p64))
                                                                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 425) (1 : ℝ))
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 32)
                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                            true ((10 : ℝ) ^ (4 : ℕ))))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                          (nat_lit 425)
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p71))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                            true ((10 : ℝ) ^ (4 : ℕ)))
                                                                                          (nat_lit 32)
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p69))
                                                                                        (nat_lit 0)
                                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                                          (Transcendence.Arith.Scl.Pack.ofLE
                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                              (nat_lit 425) (1 : ℝ))
                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                              (nat_lit 32)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                true (nat_lit 10000)
                                                                                                (nat_lit 1)))
                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                              (1 : ℝ) (nat_lit 425)
                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                _p71))
                                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                                              (nat_lit 32)
                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                _p70))
                                                                                            (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 425) (1 : ℝ))
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 32)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 10000)
                                                                                                  (nat_lit 1)))
                                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                (nat_lit 425)
                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                  _p79))
                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 10000)
                                                                                                  (nat_lit 1))
                                                                                                (nat_lit 32)
                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                  _p78))
                                                                                              (nat_lit 0)
                                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                                  (nat_lit 127)
                                                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                    (1 : ℝ)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 2)
                                                                                                      (nat_lit 1))
                                                                                                    _p80
                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                      _p77)
                                                                                                    (Transcendence.Arith.Scl.chainWW
                                                                                                      (1 : ℝ)
                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                        true (2 : ℝ))
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        true (nat_lit 2)
                                                                                                        (nat_lit 1))
                                                                                                      (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                          true (2 : ℝ))
                                                                                                        (1 : ℝ)
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                                            true
                                                                                                            (2 : ℝ))
                                                                                                          (1 : ℝ) false
                                                                                                          (nat_lit 1)
                                                                                                          (nat_lit 0)
                                                                                                          Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                                                                                      (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                          true
                                                                                                          (nat_lit 2)
                                                                                                          (nat_lit 1))
                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                          true (2 : ℝ))
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K2
                                                                                                          true)))))
                                                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 297)
                                                                                                      (1 : ℝ))
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 32)
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        true
                                                                                                        (nat_lit 625)
                                                                                                        (nat_lit 1)))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                      (1 : ℝ)
                                                                                                      (nat_lit 297)
                                                                                                      _p80)
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                      (nat_lit 32)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                        _p76))
                                                                                                    (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                        (nat_lit 297)
                                                                                                        (1 : ℝ))
                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                        (nat_lit 32)
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                          true
                                                                                                          (nat_lit 625)
                                                                                                          (nat_lit 1)))
                                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                        (nat_lit 297)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                          _p86))
                                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                          true
                                                                                                          (nat_lit 625)
                                                                                                          (nat_lit 1))
                                                                                                        (nat_lit 32)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                          _p85))
                                                                                                      (nat_lit 3)
                                                                                                      (Transcendence.Arith.Scl.Pack.sum
                                                                                                        (Transcendence.Arith.Scl.Pack.mul
                                                                                                          (nat_lit 3)
                                                                                                          (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                              (nat_lit
                                                                                                                297)
                                                                                                              (1 : ℝ))
                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                              (nat_lit
                                                                                                                128)
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                true
                                                                                                                (nat_lit
                                                                                                                  5)
                                                                                                                (nat_lit
                                                                                                                  1)))
                                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                              (1 : ℝ)
                                                                                                              (nat_lit
                                                                                                                297)
                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                _p86))
                                                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                              (nat_lit
                                                                                                                128)
                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                _p84))
                                                                                                            (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                (nat_lit
                                                                                                                  297)
                                                                                                                (1 : ℝ))
                                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                (nat_lit
                                                                                                                  128)
                                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                  true
                                                                                                                  (nat_lit
                                                                                                                    5)
                                                                                                                  (nat_lit
                                                                                                                    1)))
                                                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                (nat_lit
                                                                                                                  297)
                                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                  _p92))
                                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                  true
                                                                                                                  (nat_lit
                                                                                                                    5)
                                                                                                                  (nat_lit
                                                                                                                    1))
                                                                                                                (nat_lit
                                                                                                                  128)
                                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                  _p90))
                                                                                                              (nat_lit
                                                                                                                1)
                                                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                                                  (nat_lit
                                                                                                                    593)
                                                                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                                    (1 :
                                                                                                                      ℝ)
                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                      true
                                                                                                                      (2 :
                                                                                                                        ℝ))
                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                      _p92)
                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                      _p91)
                                                                                                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                                      (Transcendence.Arith.Scl.Rules.L
                                                                                                                        true
                                                                                                                        (2 :
                                                                                                                          ℝ))
                                                                                                                      (1 :
                                                                                                                        ℝ)
                                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                                                          true
                                                                                                                          (2 :
                                                                                                                            ℝ))
                                                                                                                        (1 :
                                                                                                                          ℝ)
                                                                                                                        false
                                                                                                                        (nat_lit
                                                                                                                          1)
                                                                                                                        (nat_lit
                                                                                                                          0)
                                                                                                                        Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                    (nat_lit
                                                                                                                      594)
                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                      true
                                                                                                                      (2 :
                                                                                                                        ℝ)))
                                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                                    (nat_lit
                                                                                                                      256)
                                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                      true
                                                                                                                      (nat_lit
                                                                                                                        5)
                                                                                                                      (nat_lit
                                                                                                                        1)))
                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                                      true
                                                                                                                      (2 :
                                                                                                                        ℝ))
                                                                                                                    (nat_lit
                                                                                                                      594)
                                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                      _p91))
                                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                                    (nat_lit
                                                                                                                      256)
                                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                      _p90))
                                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                                                      true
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
                                                                                                                        true)).1))
                                                                                                              (Eq.refl
                                                                                                                true))))
                                                                                                        (Transcendence.Arith.Scl.Pack.mul
                                                                                                          (nat_lit 127)
                                                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                              (nat_lit
                                                                                                                4)
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                true
                                                                                                                (nat_lit
                                                                                                                  5)
                                                                                                                (nat_lit
                                                                                                                  1)))
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                              true
                                                                                                              (nat_lit
                                                                                                                625)
                                                                                                              (nat_lit
                                                                                                                1))
                                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                true
                                                                                                                (nat_lit
                                                                                                                  5)
                                                                                                                (nat_lit
                                                                                                                  1))
                                                                                                              (nat_lit
                                                                                                                4)
                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                _p84))
                                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                                              _p85)
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.Kpower
                                                                                                              true
                                                                                                              (nat_lit
                                                                                                                625)
                                                                                                              (nat_lit
                                                                                                                4)
                                                                                                              (nat_lit
                                                                                                                5)
                                                                                                              (Eq.refl
                                                                                                                true)))))
                                                                                                      (Eq.refl true)))
                                                                                                  (Transcendence.Arith.Scl.Pack.mul
                                                                                                    (nat_lit 31)
                                                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                      (Transcendence.Arith.Scl.RealTerm.add
                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                          (nat_lit 4)
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                            true
                                                                                                            (nat_lit 2)
                                                                                                            (nat_lit
                                                                                                              1)))
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                          true
                                                                                                          (nat_lit 625)
                                                                                                          (nat_lit 1)))
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        true
                                                                                                        (nat_lit 10000)
                                                                                                        (nat_lit 1))
                                                                                                      (Transcendence.Arith.Scl.Pack.addM
                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                          (nat_lit 4)
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                            true
                                                                                                            (nat_lit 2)
                                                                                                            (nat_lit
                                                                                                              1)))
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                          true
                                                                                                          (nat_lit 625)
                                                                                                          (nat_lit 1))
                                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                            true
                                                                                                            (nat_lit 2)
                                                                                                            (nat_lit 1))
                                                                                                          (nat_lit 4)
                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                            _p77))
                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                          _p76))
                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                        _p78)
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.Kproduct
                                                                                                        true
                                                                                                        (nat_lit 10000)
                                                                                                        (nat_lit 4)
                                                                                                        (nat_lit 2)
                                                                                                        (nat_lit 625)
                                                                                                        (Eq.refl true)
                                                                                                        (Eq.refl
                                                                                                          true))))))
                                                                                              (Eq.refl true)))
                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                            (nat_lit 31)
                                                                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                true (nat_lit 10000)
                                                                                                (nat_lit 1))
                                                                                              (Transcendence.Arith.Scl.Rules.L
                                                                                                true
                                                                                                ((10 : ℝ) ^ (4 : ℕ)))
                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                _p70)
                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                _p69)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.liftUnit
                                                                                                true
                                                                                                ((10 : ℝ) ^ (4 : ℕ))
                                                                                                false (nat_lit 10000)
                                                                                                (nat_lit 1)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                                  (10 : ℝ) (4 : ℕ)
                                                                                                  (nat_lit 10)
                                                                                                  (nat_lit 1)
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                    (nat_lit 10)))))))
                                                                                        (Eq.refl true)))
                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                      (nat_lit 31)
                                                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                          true ((10 : ℝ) ^ (4 : ℕ)))
                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                          true (B p))
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p64)
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p65)
                                                                                        (Transcendence.Arith.Scl.liftLe
                                                                                          true ((10 : ℝ) ^ (4 : ℕ))
                                                                                          (B p) (B_ge p)
                                                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                            Transcendence.Arith.Scl.RealTerm.zero
                                                                                            ((10 : ℝ) ^ (4 : ℕ))
                                                                                            (Transcendence.Arith.Scl.Pack.zeroP
                                                                                              (Transcendence.Arith.Scl.Pack.envOf
                                                                                                _p94))
                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                              _p95)
                                                                                            (nat_lit 0)
                                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                (nat_lit 9999)
                                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                                                  (1 : ℝ)
                                                                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                                                                    (Transcendence.Arith.Scl.Pack.envOf
                                                                                                      _p94))
                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                    _p96)
                                                                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 10000)
                                                                                                  (1 : ℝ))
                                                                                                ((10 : ℝ) ^ (4 : ℕ))
                                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                  (1 : ℝ)
                                                                                                  (nat_lit 10000)
                                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                                    _p96))
                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                  _p95)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                                                  (1 : ℝ) false
                                                                                                  (nat_lit 10000)
                                                                                                  (nat_lit 0)
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                                    (10 : ℝ) (4 : ℕ)
                                                                                                    (nat_lit 10)
                                                                                                    (nat_lit 1)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                      (nat_lit 10))))))
                                                                                            (Eq.refl true))))))
                                                                                  (Eq.refl true))))
                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                              (nat_lit 31)
                                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 250)
                                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                                    (B p)))
                                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                                  (B p ^ (250 : ℕ)))
                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                                    (B p))
                                                                                  (nat_lit 250)
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p145))
                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                  _p146)
                                                                                (Transcendence.Arith.Scl.Rules.npowLit
                                                                                        true (B p) (250 : ℕ)
                                                                                        (Eq.refl true)).2.2.1)))
                                                                          (Eq.refl true)))
                                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                                                        (Transcendence.Arith.Scl.Pack.ofEq
                                                                          (Transcendence.Arith.Scl.Rules.L true
                                                                            (B p ^ (250 : ℕ))⁻¹)
                                                                          (Transcendence.Arith.Scl.RealTerm.neg
                                                                            (Transcendence.Arith.Scl.Rules.L true
                                                                              (B p ^ (250 : ℕ))))
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p140)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p139)
                                                                          (Transcendence.Arith.Scl.Rules.inv_rules true
                                                                              (B p ^ (250 : ℕ))).1)))
                                                                    (Eq.refl true)))
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                    (Transcendence.Arith.Scl.RealTerm.neg
                                                                      (Transcendence.Arith.Scl.Rules.L true
                                                                        (B p ^ (250 : ℕ))⁻¹))
                                                                    (Transcendence.Arith.Scl.Rules.L true
                                                                      (B p ^ (250 : ℕ))⁻¹⁻¹)
                                                                    (Transcendence.Arith.Scl.Pack.negM
                                                                      (Transcendence.Arith.Scl.Rules.L true
                                                                        (B p ^ (250 : ℕ))⁻¹)
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p134))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p135)
                                                                    (Transcendence.Arith.Scl.Rules.inv_rules true
                                                                        (B p ^ (250 : ℕ))⁻¹).1)))
                                                              (Eq.refl true))))
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 27625)
                                                                (1 : ℝ))
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                  (B p ^ (130 : ℕ))))
                                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                (nat_lit 27625) _p130)
                                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p127))
                                                              (Transcendence.Arith.Scl.Pack.concludeLE
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 27625)
                                                                  (1 : ℝ))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                    (B p ^ (130 : ℕ))))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 27625)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p153))
                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                    (B p ^ (130 : ℕ)))
                                                                  (nat_lit 16)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p152))
                                                                (nat_lit 1)
                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 129)
                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 425) (1 : ℝ))
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 32)
                                                                        (Transcendence.Arith.Scl.Rules.L true (B p)))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 425)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p153))
                                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p151))
                                                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 425) (1 : ℝ))
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 32)
                                                                          (Transcendence.Arith.Scl.Rules.L true (B p)))
                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                          (nat_lit 425)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p66))
                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                          (Transcendence.Arith.Scl.Rules.L true (B p))
                                                                          (nat_lit 32)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                                        (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                          (Transcendence.Arith.Scl.Pack.ofLE
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 425) (1 : ℝ))
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 32)
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                ((10 : ℝ) ^ (4 : ℕ))))
                                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                              (nat_lit 425)
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p66))
                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                              (nat_lit 32)
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p64))
                                                                            (Transcendence.Arith.Scl.Pack.concludeLE
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 425) (1 : ℝ))
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 32)
                                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                                  ((10 : ℝ) ^ (4 : ℕ))))
                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                (nat_lit 425)
                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                  _p71))
                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                                  ((10 : ℝ) ^ (4 : ℕ)))
                                                                                (nat_lit 32)
                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                  _p69))
                                                                              (nat_lit 0)
                                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 425) (1 : ℝ))
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 32)
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                      true (nat_lit 10000) (nat_lit 1)))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (1 : ℝ) (nat_lit 425)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p71))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                    (nat_lit 32)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p70))
                                                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 425) (1 : ℝ))
                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                      (nat_lit 32)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                        true (nat_lit 10000)
                                                                                        (nat_lit 1)))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                      (nat_lit 425)
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p79))
                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                        true (nat_lit 10000)
                                                                                        (nat_lit 1))
                                                                                      (nat_lit 32)
                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                        _p78))
                                                                                    (nat_lit 0)
                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                        (nat_lit 127)
                                                                                        (Transcendence.Arith.Scl.Pack.ofLE
                                                                                          (1 : ℝ)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            true (nat_lit 2)
                                                                                            (nat_lit 1))
                                                                                          _p80
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p77)
                                                                                          (Transcendence.Arith.Scl.chainWW
                                                                                            (1 : ℝ)
                                                                                            (Transcendence.Arith.Scl.Rules.L
                                                                                              true (2 : ℝ))
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              true (nat_lit 2)
                                                                                              (nat_lit 1))
                                                                                            (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                              (Transcendence.Arith.Scl.Rules.L
                                                                                                true (2 : ℝ))
                                                                                              (1 : ℝ)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                  true (2 : ℝ))
                                                                                                (1 : ℝ) false
                                                                                                (nat_lit 1) (nat_lit 0)
                                                                                                Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                                                                            (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                true (nat_lit 2)
                                                                                                (nat_lit 1))
                                                                                              (Transcendence.Arith.Scl.Rules.L
                                                                                                true (2 : ℝ))
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K2
                                                                                                true)))))
                                                                                      (Transcendence.Arith.Scl.Pack.sum
                                                                                        (Transcendence.Arith.Scl.Pack.ofLE
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 297) (1 : ℝ))
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 32)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              true (nat_lit 625)
                                                                                              (nat_lit 1)))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                            (1 : ℝ) (nat_lit 297) _p80)
                                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                                            (nat_lit 32)
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p76))
                                                                                          (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                              (nat_lit 297) (1 : ℝ))
                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                              (nat_lit 32)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                true (nat_lit 625)
                                                                                                (nat_lit 1)))
                                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                                              (nat_lit 297)
                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                _p86))
                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                true (nat_lit 625)
                                                                                                (nat_lit 1))
                                                                                              (nat_lit 32)
                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                _p85))
                                                                                            (nat_lit 3)
                                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                (nat_lit 3)
                                                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 297)
                                                                                                    (1 : ℝ))
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 128)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 5)
                                                                                                      (nat_lit 1)))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                    (1 : ℝ)
                                                                                                    (nat_lit 297)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                      _p86))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                    (nat_lit 128)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                                      _p84))
                                                                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 297)
                                                                                                      (1 : ℝ))
                                                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                      (nat_lit 128)
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        true (nat_lit 5)
                                                                                                        (nat_lit 1)))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                      (nat_lit 297)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                        _p92))
                                                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        true (nat_lit 5)
                                                                                                        (nat_lit 1))
                                                                                                      (nat_lit 128)
                                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                                        _p90))
                                                                                                    (nat_lit 1)
                                                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                                                      (Transcendence.Arith.Scl.Pack.mul
                                                                                                        (nat_lit 593)
                                                                                                        (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                          (1 : ℝ)
                                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                                            true
                                                                                                            (2 : ℝ))
                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                            _p92)
                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                            _p91)
                                                                                                          (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                            (Transcendence.Arith.Scl.Rules.L
                                                                                                              true
                                                                                                              (2 : ℝ))
                                                                                                            (1 : ℝ)
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                              (Transcendence.Arith.Scl.Rules.L
                                                                                                                true
                                                                                                                (2 : ℝ))
                                                                                                              (1 : ℝ)
                                                                                                              false
                                                                                                              (nat_lit
                                                                                                                1)
                                                                                                              (nat_lit
                                                                                                                0)
                                                                                                              Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                          (nat_lit 594)
                                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                                            true
                                                                                                            (2 : ℝ)))
                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                          (nat_lit 256)
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                            true
                                                                                                            (nat_lit 5)
                                                                                                            (nat_lit
                                                                                                              1)))
                                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                          (Transcendence.Arith.Scl.Rules.L
                                                                                                            true
                                                                                                            (2 : ℝ))
                                                                                                          (nat_lit 594)
                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                            _p91))
                                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                          (nat_lit 256)
                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                            _p90))
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                                            true
                                                                                                            (nat_lit 5)
                                                                                                            (nat_lit
                                                                                                              256)
                                                                                                            (nat_lit
                                                                                                              594)
                                                                                                            (nat_lit
                                                                                                              595)
                                                                                                            (Eq.refl
                                                                                                              true)
                                                                                                            (Eq.refl
                                                                                                              true)).1))
                                                                                                    (Eq.refl true))))
                                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                                (nat_lit 127)
                                                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 4)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 5)
                                                                                                      (nat_lit 1)))
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 625)
                                                                                                    (nat_lit 1))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 5)
                                                                                                      (nat_lit 1))
                                                                                                    (nat_lit 4)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                      _p84))
                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                    _p85)
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.Kpower
                                                                                                    true (nat_lit 625)
                                                                                                    (nat_lit 4)
                                                                                                    (nat_lit 5)
                                                                                                    (Eq.refl true)))))
                                                                                            (Eq.refl true)))
                                                                                        (Transcendence.Arith.Scl.Pack.mul
                                                                                          (nat_lit 31)
                                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                            (Transcendence.Arith.Scl.RealTerm.add
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 4)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 2)
                                                                                                  (nat_lit 1)))
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                true (nat_lit 625)
                                                                                                (nat_lit 1)))
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                              true (nat_lit 10000)
                                                                                              (nat_lit 1))
                                                                                            (Transcendence.Arith.Scl.Pack.addM
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 4)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 2)
                                                                                                  (nat_lit 1)))
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                true (nat_lit 625)
                                                                                                (nat_lit 1))
                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 2)
                                                                                                  (nat_lit 1))
                                                                                                (nat_lit 4)
                                                                                                (Transcendence.Arith.Scl.Pack.atomM
                                                                                                  _p77))
                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                _p76))
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p78)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.Kproduct
                                                                                              true (nat_lit 10000)
                                                                                              (nat_lit 4) (nat_lit 2)
                                                                                              (nat_lit 625)
                                                                                              (Eq.refl true)
                                                                                              (Eq.refl true))))))
                                                                                    (Eq.refl true)))
                                                                                (Transcendence.Arith.Scl.Pack.mul
                                                                                  (nat_lit 31)
                                                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                      true (nat_lit 10000) (nat_lit 1))
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      true ((10 : ℝ) ^ (4 : ℕ)))
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p70)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p69)
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.liftUnit
                                                                                      true ((10 : ℝ) ^ (4 : ℕ)) false
                                                                                      (nat_lit 10000) (nat_lit 1)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                        (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                                                        (nat_lit 1)
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                          (nat_lit 10)))))))
                                                                              (Eq.refl true)))
                                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                ((10 : ℝ) ^ (4 : ℕ)))
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                (B p))
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p64)
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p65)
                                                                              (Transcendence.Arith.Scl.liftLe true
                                                                                ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                                                    (Transcendence.Arith.Scl.Pack.envOf
                                                                                      _p94))
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p95)
                                                                                  (nat_lit 0)
                                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                      (nat_lit 9999)
                                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                                        (1 : ℝ)
                                                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                                                          (Transcendence.Arith.Scl.Pack.envOf
                                                                                            _p94))
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p96)
                                                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                        (nat_lit 10000) (1 : ℝ))
                                                                                      ((10 : ℝ) ^ (4 : ℕ))
                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                        (1 : ℝ) (nat_lit 10000)
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p96))
                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                        _p95)
                                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                        ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                                                        false (nat_lit 10000)
                                                                                        (nat_lit 0)
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                          (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                                                          (nat_lit 1)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                            (nat_lit 10))))))
                                                                                  (Eq.refl true))))))
                                                                        (Eq.refl true))))
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 130)
                                                                        (Transcendence.Arith.Scl.Rules.L true (B p)))
                                                                      (Transcendence.Arith.Scl.Rules.L true
                                                                        (B p ^ (130 : ℕ)))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                        (Transcendence.Arith.Scl.Rules.L true (B p))
                                                                        (nat_lit 130)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p151))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p152)
                                                                      (Transcendence.Arith.Scl.Rules.npowLit true (B p)
                                                                              (130 : ℕ) (Eq.refl true)).2.2.1)))
                                                                (Eq.refl true))))
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                                              (Transcendence.Arith.Scl.RealTerm.add
                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                  (B p ^ (250 : ℕ))⁻¹⁻¹)
                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                  (B p ^ (130 : ℕ))))
                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)))
                                                              (Transcendence.Arith.Scl.Pack.addM
                                                                (Transcendence.Arith.Scl.Rules.L true
                                                                  (B p ^ (250 : ℕ))⁻¹⁻¹)
                                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ)))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p128)
                                                                (Transcendence.Arith.Scl.Pack.atomM _p127))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p126)
                                                              ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                                                        (B p ^ (250 : ℕ))⁻¹⁻¹
                                                                                        (B p ^
                                                                                          (130 :
                                                                                            ℕ))).2.2.2.2.2.2.2.2.2.2.1
                                                                ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                                      (B p ^ (250 : ℕ))⁻¹⁻¹ (B p ^ (130 : ℕ))).1
                                                                  ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                                          (B p ^ (250 : ℕ))⁻¹).2.1
                                                                    ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                                            (B p ^ (250 : ℕ))).2.1
                                                                      ((Transcendence.Arith.Scl.Rules.npowLit true (B p)
                                                                              (250 : ℕ) (Eq.refl true)).2.1
                                                                        (Transcendence.Arith.Scl.chainSW
                                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                                          ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                                            Transcendence.Arith.Scl.RealTerm.zero
                                                                            ((10 : ℝ) ^ (4 : ℕ))
                                                                            (Transcendence.Arith.Scl.Pack.zeroP
                                                                              (Transcendence.Arith.Scl.Pack.envOf _p94))
                                                                            (Transcendence.Arith.Scl.Pack.atomM _p95)
                                                                            (nat_lit 0)
                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                (nat_lit 9999)
                                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                                  (1 : ℝ)
                                                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                                                    (Transcendence.Arith.Scl.Pack.envOf
                                                                                      _p94))
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p96)
                                                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 10000) (1 : ℝ))
                                                                                ((10 : ℝ) ^ (4 : ℕ))
                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                  (1 : ℝ) (nat_lit 10000)
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p96))
                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                  _p95)
                                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                  ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                                                                  (nat_lit 10000) (nat_lit 0)
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                    (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                                                    (nat_lit 1)
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                      (nat_lit 10))))))
                                                                            (Eq.refl true))
                                                                          (B_ge p)))))
                                                                  ((Transcendence.Arith.Scl.Rules.npowLit true (B p)
                                                                          (130 : ℕ) (Eq.refl true)).2.1
                                                                    (Transcendence.Arith.Scl.chainSW
                                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                                      ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                        ((10 : ℝ) ^ (4 : ℕ))
                                                                        (Transcendence.Arith.Scl.Pack.zeroP
                                                                          (Transcendence.Arith.Scl.Pack.envOf _p94))
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p95)
                                                                        (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                            (nat_lit 9999)
                                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                                              (1 : ℝ)
                                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                                (Transcendence.Arith.Scl.Pack.envOf
                                                                                  _p94))
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p96)
                                                                              Transcendence.Arith.Scl.Rules.one_rule))
                                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 10000) (1 : ℝ))
                                                                            ((10 : ℝ) ^ (4 : ℕ))
                                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                              (nat_lit 10000)
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p96))
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p95)
                                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                              ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                                                              (nat_lit 10000) (nat_lit 0)
                                                                              (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                                                (nat_lit 1)
                                                                                (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                  (nat_lit 10))))))
                                                                        (Eq.refl true))
                                                                      (B_ge p)))))))))
                                                      (Eq.refl true))))
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                                                      (Transcendence.Arith.Scl.Rules.L true
                                                        ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))))
                                                    (Transcendence.Arith.Scl.RealTerm.add
                                                      ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576)
                                                        (1 : ℝ)))
                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                      (Transcendence.Arith.Scl.Rules.L true
                                                        ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)))
                                                      (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p118))
                                                    (Transcendence.Arith.Scl.Pack.addP
                                                      (Transcendence.Arith.Scl.Pack.atomP _p119)
                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p121))
                                                    ((Transcendence.Arith.Scl.Rules.log_rules true
                                                            ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))).2.1
                                                      ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                                    (B p ^ (250 : ℕ))⁻¹⁻¹ (B p ^ (130 : ℕ))).2.2.2.2.1
                                                        ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                                    (B p ^ (250 : ℕ))⁻¹).2.2.2.1
                                                          ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                                      (B p ^ (250 : ℕ))).2.2.2.1
                                                            (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (250 : ℕ)
                                                                (Transcendence.Arith.Scl.Rules.powEven
                                                                  (nat_lit 125))).1))
                                                        (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (130 : ℕ)
                                                            (Transcendence.Arith.Scl.Rules.powEven (nat_lit 65))).1)))))
                                              (Eq.refl true))))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                            ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)))
                                          ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                          (Transcendence.Arith.Scl.Pack.scaleM ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))
                                            (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p113))
                                          (Transcendence.Arith.Scl.Pack.atomP _p112)
                                          (Transcendence.Arith.Scl.Monomial.Proof.dist (B p ^ (250 : ℕ))⁻¹⁻¹
                                            ((2 : ℝ) * B p ^ (130 : ℕ))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (130 : ℕ)))
                                            ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                              ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.join
                                              ((B p ^ (250 : ℕ))⁻¹⁻¹ * ((2 : ℝ) * B p ^ (130 : ℕ)))
                                              ((2 : ℝ) * B p ^ (130 : ℕ) * (B p ^ (250 : ℕ))⁻¹⁻¹)
                                              ((2 : ℝ) * B p ^ (130 : ℕ) * ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                              (Transcendence.Arith.Scl.Monomial.Proof.merge (B p ^ (250 : ℕ))⁻¹⁻¹
                                                ((2 : ℝ) * B p ^ (130 : ℕ)) ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                                ((2 : ℝ) * B p ^ (130 : ℕ) * (1 : ℝ))
                                                ((2 : ℝ) * B p ^ (130 : ℕ) * ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (B p ^ (250 : ℕ))⁻¹⁻¹)
                                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                                  ((2 : ℝ) * B p ^ (130 : ℕ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                                  ((2 : ℝ) * B p ^ (130 : ℕ)) ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ)) (1 : ℝ)
                                                  ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.right
                                                    ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ)))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.merge ((2 : ℝ) * B p ^ (130 : ℕ))
                                                (B p ^ (250 : ℕ))⁻¹⁻¹ ((2 : ℝ) * B p ^ (130 : ℕ) * (1 : ℝ))
                                                ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                                ((2 : ℝ) * B p ^ (130 : ℕ) * ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                                  ((2 : ℝ) * B p ^ (130 : ℕ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (B p ^ (250 : ℕ))⁻¹⁻¹)
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                                  ((2 : ℝ) * B p ^ (130 : ℕ)) (1 : ℝ) ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                                  ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.left
                                                    ((B p ^ (250 : ℕ))⁻¹⁻¹ * (1 : ℝ))))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.scale (B p ^ (250 : ℕ))⁻¹⁻¹
                                              (nat_lit 2) (B p ^ (130 : ℕ)) ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                                ((B p ^ (250 : ℕ))⁻¹⁻¹ * B p ^ (130 : ℕ))))
                                            (Transcendence.Arith.Scl.Rules.Scale.linear ((2 : ℝ) * B p ^ (130 : ℕ))
                                              (B p ^ (130 : ℕ)) false (nat_lit 2) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (130 : ℕ)) false
                                                (nat_lit 2) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Rules.nat_ceil
                                        ((2 : ℝ) * B p ^ (130 : ℕ) / (B p ^ (250 : ℕ))⁻¹)).1))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 659406844)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p183))
                                    _p187 Transcendence.Arith.Scl.Rules.one_rule))))
                            (Eq.refl true))))
                      (Eq.refl true))))))))))
    (Eq.refl true)
)

theorem wf_lt_g : p.wf < p.g := by exact (
Classical.byContradiction fun (h : ¬(B p ^ (250 : ℕ))⁻¹ < (B p ^ (200 : ℕ))⁻¹) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 272912));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.full _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.tail _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.full _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p14;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.atomP _p25;
  let _p29 := Transcendence.Arith.Scl.Pack.atomM _p23;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
            (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹) (Transcendence.Arith.Scl.Pack.atomM _p14)
              (Transcendence.Arith.Scl.Pack.atomP _p12)
              (Transcendence.Arith.Scl.liftLe true (B p ^ (200 : ℕ))⁻¹ (B p ^ (250 : ℕ))⁻¹
                (Transcendence.Arith.Scl.Asym.realNLt (B p ^ (250 : ℕ))⁻¹ (B p ^ (200 : ℕ))⁻¹ h)
                ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).2.1
                  ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ) (Eq.refl true)).2.1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p16))
                        (Transcendence.Arith.Scl.Pack.atomM _p17) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p16))
                              (Transcendence.Arith.Scl.Pack.atomP _p18) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                              (Transcendence.Arith.Scl.Pack.atomM _p18))
                            (Transcendence.Arith.Scl.Pack.atomP _p17)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                              (nat_lit 10000) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                        (Eq.refl true))
                      (B_ge p)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 21249)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p11))
                (Transcendence.Arith.Scl.Pack.atomP _p26) Transcendence.Arith.Scl.Rules.one_rule))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 21249)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p26) (Transcendence.Arith.Scl.Pack.atomP _p23)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))))
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
              (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                (Transcendence.Arith.Scl.Pack.atomP _p13))
              (Transcendence.Arith.Scl.Pack.atomP _p14)
              (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).1))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p12) (Transcendence.Arith.Scl.Pack.atomM _p27)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p13) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 200) _p28)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ) (Eq.refl true)).2.2.1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (Transcendence.Arith.Scl.Rules.L true (B p)))
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ)))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 250)
                (Transcendence.Arith.Scl.Pack.atomM _p25))
              (Transcendence.Arith.Scl.Pack.atomP _p27)
              (Transcendence.Arith.Scl.Rules.npowLit true (B p) (250 : ℕ) (Eq.refl true)).2.2.1))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1599)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p22)
                (Transcendence.Arith.Scl.Pack.atomP _p24)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1599)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p21))
                  (Transcendence.Arith.Scl.Pack.atomM _p20))
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 6399)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p29
                (Transcendence.Arith.Scl.Pack.atomP _p21) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1599)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p19))
                (Transcendence.Arith.Scl.Pack.atomP _p20)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                  (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p29)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p19))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1599)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p24) _p28
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p16))
                    (Transcendence.Arith.Scl.Pack.atomM _p17) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p16))
                          (Transcendence.Arith.Scl.Pack.atomP _p18) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p18))
                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))))))
    (Eq.refl true)
)

theorem cut_zero : p.fan.cut 0 = -p.U := by simp [fan]

theorem cut_last : p.fan.cut (Fin.last _) = p.U := by
  change -p.U + p.mesh * (p.count : ℝ) = _
  rw [mesh, div_mul_cancel₀ _ (Nat.cast_pos.mpr p.count_pos).ne']
  ring

variable {p} {P : Plane}

namespace Bin

variable {i : p.Bin}

private theorem reg_iff : i.reg ↔ ∃ j, i = Fan.Bin.mid j := by
  cases i <;> simp [reg]
  exact ⟨_, rfl⟩

theorem reg.length (h : i.reg) : i.hi - i.lo = p.mesh := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp [hi, lo, fan]
  ring

theorem reg.lo_lt_hi (h : i.reg) : i.lo < i.hi :=
  sub_pos.mp <| h.length.symm ▸ p.mesh_pos

theorem reg.neg_U_le_lo (h : i.reg) : -p.U ≤ i.lo := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_zero]
  exact p.fan.mono (Fin.zero_le _)

theorem reg.hi_le_U (h : i.reg) : i.hi ≤ p.U := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_last]
  exact p.fan.mono (Fin.le_last _)

theorem reg.abs_le (h : i.reg) {t : ℝ} (ht : t ∈ i.I) : |t| ≤ p.U :=
  _root_.abs_le.mpr ⟨h.neg_U_le_lo.trans ht.1, ht.2.trans h.hi_le_U⟩

theorem reg.dist_le (h : i.reg) {t u : ℝ} (ht : t ∈ i.I) (hu : u ∈ i.I) :
    |t - u| ≤ p.wf := by
  refine le_trans ?_ p.mesh_le
  rw [← h.length, abs_sub_le_iff]
  exact ⟨sub_le_sub ht.2 hu.1, sub_le_sub hu.2 ht.1⟩

private theorem inner_x : ⟪p.fan.x, P⟫ = P 0 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

private theorem inner_y : ⟪p.fan.y, P⟫ = P 1 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

/-- For regular bins, the open sector is exactly the open interval of
slopes in the positive-horizontal half-plane. -/
theorem reg.sector_iff (h : i.reg) :
    P ∈ i.sector ↔ 0 < P 0 ∧ slope P ∈ Ioo i.lo i.hi := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y,
    slope, mem_Ioo, lo, hi]
  refine and_congr_right fun h => ?_
  rw [lt_div_iff₀ h, div_lt_iff₀ h]

theorem reg.sector (h : i.reg) (hP : P ∈ i.sector) :
    0 < P 0 ∧ slope P ∈ i.I :=
  (h.sector_iff.mp hP).imp_right fun h => ⟨h.1.le, h.2.le⟩

theorem reg.cover (h : i.reg) (hP : 0 < P 0) (hs : slope P ∈ i.I) :
    P ∈ p.fan.cover i := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [Fan.cover, mem_ofPred_eq, inner_x, inner_y]
  exact ⟨hP.le, (le_div_iff₀ hP).mp hs.1, (div_le_iff₀ hP).mp hs.2⟩

theorem reg_of_mem (h : P ∈ i.sector) (hs : 0 < P 0) (hb : |slope P| ≤ p.U) :
    i.reg := by
  cases i with
  | back =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x] at h
    exact (not_lt_of_ge hs.le h).elim
  | low =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_zero] at h
    exact (not_lt_of_ge ((le_div_iff₀ hs).mp (abs_le.mp hb).1) h.2).elim
  | mid => trivial
  | high =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_last] at h
    exact (not_lt_of_ge ((div_le_iff₀ hs).mp (abs_le.mp hb).2) h.2).elim

theorem acceptX (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : t ≤ -(2 * p.g)) : i.AcceptX := by
  refine ⟨h, ?_⟩
  linarith only [ht.1, ht', h.length, p.mesh_le, p.wf_lt_g]

theorem acceptY (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : 2 * p.g ≤ t) : i.AcceptY := by
  refine ⟨h, ?_⟩
  linarith only [ht.2, ht', h.length, p.mesh_le, p.wf_lt_g]

end Bin

/-- Every bounded slope is covered by a regular bin (closed interval;
coverage is not claimed for open sectors). -/
theorem exists_reg_bin (p : Params q) {t : ℝ} (h : |t| ≤ p.U) :
    ∃ i : p.Bin, i.reg ∧ t ∈ i.I := by
  by_contra! hall
  have step (j : Fin p.count) (hj : p.fan.cut j.castSucc ≤ t) : p.fan.cut j.succ < t :=
    lt_of_not_ge fun h' => hall (.mid j) trivial ⟨hj, h'⟩
  have all (j : Fin (p.count + 1)) : p.fan.cut j ≤ t := by
    induction j using Fin.induction with
    | zero => rw [cut_zero]; exact (abs_le.mp h).1
    | succ i hi => exact (step i hi).le
  let j : Fin p.count := ⟨p.count - 1, Nat.sub_lt p.count_pos (by decide)⟩
  have heq : j.succ = Fin.last _ := Fin.ext (Nat.sub_add_cancel p.count_pos)
  have := step j (all _)
  rw [heq, cut_last] at this
  exact not_lt_of_ge (abs_le.mp h).2 this

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
