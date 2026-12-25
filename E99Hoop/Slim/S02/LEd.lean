module

public import E99Hoop.Slim.S02.LNum
public import E99Hoop.Cert.EStage

@[expose] public section

/-!
# The level function: the tables of `E` for the offsets of a level
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Sound

namespace Ed

theorem getD_mapL {α β : Type} (f : α → β) (l : List α) {e : ℕ} (d : α) (d' : β) (h : e < l.length) : (mapL f l).getD e d' = f (l.getD e d) := by
  rw [mapL_eq, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map, List.getD_eq_getElem _ _ h]

theorem circR_in {a : ℕ} (ha : a ≤ 1048576) : 1 / 2 ≤ circR (π / 6 + ang a) ∧ circR (π / 6 + ang a) ≤ 1 := by
  have h1 := Num.sin_lo ha
  have h2 := Real.sin_le_one (π / 6 + ang a)
  have h3 : 0 < 2 * Real.sin (π / 6 + ang a) := by linarith
  unfold circR
  rw [div_le_div_iff₀ (by norm_num) h3, div_le_iff₀ h3]
  constructor <;> linarith

theorem q_lt {Ws : List (List WaveCoef)} (h : WavesOK Ws) : ∀ g ∈ wavesOf Ws, ∀ w ∈ g, w.q < 5 := by
  intro g hg w hw
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hg'
  rw [← List.getD_eq_getElem Ws [] hp] at hw'
  exact Nat.lt_succ_of_le ((h.2 p (by rw [← h.1]; exact hp)).2 w' hw').2

theorem rec_Dc {A : Lvl} {B : ℕ → Lvl → Lvl} {D : ℕ} (hA : A.Dc = D) (hB : ∀ n x, (B n x).Dc = D) (n : ℕ) : (@Nat.rec (fun _ => Lvl) A B n).Dc = D := by
  cases n with
  | zero => exact hA
  | succ n => exact hB _ _

end Ed

/-- **The tables of `E`.** -/
theorem eStmt : EStmt := by
  intro Ws P G circ gs l L T h
  unfold levS levC at h
  rw [andB_iff, andB_iff] at h
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  have ha : L.a ≤ 1048576 := ble_iff.1 h1
  obtain ⟨M, hM⟩ := T.pow
  obtain ⟨R0, R1⟩ := Ed.circR_in ha
  have h5 : G.groups.length = 5 := by rw [T.groups, wavesOf, List.length_map]; exact T.waves.1
  have hq : ∀ g ∈ G.groups, ∀ w ∈ g, w.q < 5 := by rw [T.groups]; exact Ed.q_lt T.waves
  have hl : (offsOf P L).length = L.fs.length := by rw [offsOf, mapL_eq, List.length_map]
  have hO := off_of ha h2 ⟨0, 0, 0⟩
  have H := fun (e : ℕ) (he : e < (offsOf P L).length) =>
    eStage P G M (circR (π / 6 + ang L.a)) ((offsOf P L).getD e ⟨0, 0, 0⟩) T.good hM R0 R1 (hO e he).1 (hO e he).2 h5 hq
  choose! ed hed using H
  refine ⟨ed, fun e he => ?_, fun e he => (hed e he).2.2⟩
  rw [← hl] at he
  rw [esL, Ed.getD_mapL _ _ ⟨0, 0, 0⟩ _ he]
  exact ⟨(hed e he).1, (hed e he).2.1⟩

theorem lvl_Dc (st Dc : ℕ) (ps : List S04.Pan) : (lvlOf st Dc ps).Dc = Dc := by
  unfold lvlOf
  beta_reduce
  refine Ed.rec_Dc (D := Dc) ?_ (fun _ _ => ?_) _ <;> rfl

end E99Hoop.Slim.S02.Lev
