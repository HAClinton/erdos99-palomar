module

public import E99Hoop.Cert.Spec
public import E99Hoop.Cert.RealsSpec

@[expose] public section

/-!
# Push PAIRCERT: the join of the pieces (statements only)

`TabOK`: what the literal tables of one layout (table `T`, class, number of turns) must satisfy; `GroupSound`: with it, `groupOK … = true` and `realOK … = true` give the margin
(`GridMargin`, in `Statement.lean`) of every shape of a group. `Sh` is the form in which the tree check (`TreeCheck.lean`) takes the certified shapes.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

/-- A certified shape: `(a, u, v)` in units has the margin `m/2^60`. -/
structure Sh where
  a : ℕ
  u : ℕ
  v : ℕ
  m : ℕ
deriving DecidableEq, Repr

/-- What a certified shape means for the table `ws` with the constants `C`. -/
def Sh.Holds (ws : List WaveCoef) (C : StepConst) (s : Sh) : Prop := GridMargin ws C s.a s.u s.v ((s.m : ℝ) / 2 ^ 60)

/-- The shapes of a group with their margins. -/
def shs (g : Group) (ms : List ℕ) : List Sh := List.zipWith (fun (s : Shape) (m : ℕ) => ⟨g.a, s.b1, s.b2, m⟩) g.shapes ms

/-- The literal tables of one layout are right: `eT` bounds the rounding of the cosines of the positions, `gs` the sum of all `‖g_k‖` at a node, `rest/2^60` five quarters of all errors
but that of the cubic between the turns. The five quarters: the coefficients of a control value of the cubic add up to at most `90/72`. -/
structure TabOK (T : List IntWave) (C : StepConst) (P : Par) (G : Glob) (circ : Circ) (xs : List XRow) (eT gs : ℝ) (rest : ℕ) : Prop where
  good : P.Good
  groups : G.groups = wavesOf (groupsW T)
  pow : ∃ M : ℕ, PowOK P G M
  tab : ∃ td : Dig, CircHolds P G.groups circ td ∧ CircBd P G.groups td ∧ CircOK P (groupsW T) td
  gsum : ∀ i : ℕ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ gs
  pos : ∃ ct sn : ℕ → ℤ, TrigHolds P G.tr ct sn ∧ TrigBd P ct sn ∧ TrigOK P ct sn eT ∧ (∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) ∧ ∀ x < 25, ∃ xr ∈ xs, XHolds P xr ct sn x
  eT_mem : 0 ≤ eT ∧ eT ≤ 1
  gs_mem : 0 ≤ gs ∧ gs ≤ 1
  EE_le : (2560 : ℝ) ≤ 2 ^ P.su / 1000
  rest_ok : 5 / 4 * (ErrBound P 2560 eT gs (groupsW T).flatten.length + 6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 6 * (1.1 * C.a10 + C.c01) * fine P 1) ≤ (rest : ℝ) / 2 ^ 60

/-- **One group:** both kernel functions true, the tables right: every shape of the group has its margin. -/
def GroupSound : Prop :=
  ∀ (T : List IntWave) (C : StepConst) (cn : KConst) (P : Par) (G : Glob) (circ : Circ) (xs : List XRow) (eT gs : ℝ) (rest rho : ℕ) (g : Group) (ms : List ℕ),
    (T = tableR ∨ T = tableA) → StepBounds (T.map IntWave.toCoef) C → cn.Is C → TabOK T C P G circ xs eT gs rest →
    groupOK P.con G circ xs g = true → realOK P cn rest rho g ms = true → ∀ s ∈ shs g ms, s.Holds (T.map IntWave.toCoef) C

/-- A smaller margin is easier. -/
theorem Sh.Holds.mono {ws : List WaveCoef} {C : StepConst} {a u v m m' : ℕ} (h : Sh.Holds ws C ⟨a, u, v, m⟩) (hm : m' ≤ m) : Sh.Holds ws C ⟨a, u, v, m'⟩ := by
  obtain ⟨n, c, hn, hg, hc⟩ := h
  refine ⟨n, c, hn, hg, hc.trans ?_⟩
  have : (m' : ℝ) ≤ m := by exact_mod_cast hm
  have : (m' : ℝ) / 2 ^ 60 ≤ (m : ℝ) / 2 ^ 60 := by gcongr
  simpa using neg_le_neg this

end

end E99Hoop.PairCert
