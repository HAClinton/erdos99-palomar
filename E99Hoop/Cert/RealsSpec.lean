module

public import E99Hoop.Cert.Spec
public import E99Hoop.Cert.RealsKernel

@[expose] public section

/-! # What `realOK` proves (push PAIRCERT, task F). Written by `cert/hf/gen_tab.py`; the proof: `Reals.lean`. -/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

/- ### What it proves -/

/-- The thousandths are the constants of `C`. -/
structure KConst.Is (cn : KConst) (C : StepConst) : Prop where
  h40 : C.c40 = (cn.k40 : ℝ) / 1000
  h31 : C.c31 = (cn.k31 : ℝ) / 1000
  h22 : C.c22 = (cn.k22 : ℝ) / 1000
  h21 : C.c21 = (cn.k21 : ℝ) / 1000
  h13 : C.c13 = (cn.k13 : ℝ) / 1000
  h12 : C.c12 = (cn.k12 : ℝ) / 1000
  h11 : C.c11 = (cn.k11 : ℝ) / 1000
  h04 : C.c04 = (cn.k04 : ℝ) / 1000
  h03 : C.c03 = (cn.k03 : ℝ) / 1000
  h02 : C.c02 = (cn.k02 : ℝ) / 1000
  h01 : C.c01 = (cn.k01 : ℝ) / 1000

theorem kR_is : kR.Is constR := by constructor <;> norm_num [kR, constR]
theorem kA_is : kA.Is constA := by constructor <;> norm_num [kA, constA]

/-- Everything about real numbers that the correctness of one shape needs. The arcs are right to one fine unit (`δ = fine P 1 = 30°/2^(20+ff)`); `margin` holds with the error of the
cubic and with `rest/2^60` for all other errors. -/
structure RealGood (P : Par) (C : StepConst) (rest a : ℕ) (offs : List Off) (s : Shape) (m : ℕ) : Prop where
  fits : ShapeFits P a offs s
  t_le : s.t ≤ 2 * P.k0
  angle : AngleShape (π / 6 + ang a) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2) (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2))
  arc1 : |fine P s.B1 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b1))| ≤ fine P 1
  arc2 : |fine P s.B2 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b2))| ≤ fine P 1
  arc3 : |fine P s.B3 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)))| ≤ fine P 1
  margin : ((s.t : ℝ) - P.k0) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) - excess (π / 6 + ang a) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2) +
    turnErr C (circR (π / 6 + ang a)) P.n + (rest : ℝ) / 2 ^ 60 ≤ -((m : ℝ) / 2 ^ 60)

/-- **The soundness of the second kernel function.** -/
def RealsSound : Prop :=
  ∀ (P : Par) (C : StepConst) (cn : KConst) (rest rho : ℕ) (g : Group) (ms : List ℕ), P.Good → cn.Is C → realOK P cn rest rho g ms = true →
    0 < g.offs.length ∧ (∀ o ∈ g.offs, OffOK P (circR (π / 6 + ang g.a)) o ∧ o.f ≤ P.st) ∧ List.Forall₂ (RealGood P C rest g.a g.offs) g.shapes ms

end E99Hoop.PairCert
