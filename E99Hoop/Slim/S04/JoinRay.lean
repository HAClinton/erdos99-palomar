module

public import E99Hoop.Slim.S04.Join
public import E99Hoop.Slim.S04.Ray

@[expose] public section

/-!
# Chunks of every kind to one certificate, with rays at the unit triangle

`Join.lean` with `raysB` (`Ray.lean`) in the place of the leaf `t` and of `tipRB`: the covering reaches up to the level `2^20 - w`, the rays go on from there.

* `CertY`: what is known of a table; `CertY.sorted`: its certificate; `existsWave_of_rays`: two of them give `ExistsWave 0.198`.
-/

set_option autoImplicit false

open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04

noncomputable section

variable {T : List IntWave} {K : LConst} {C : StepConst}

/-- All records of the chunks `L` are true, if the chunks are. -/
theorem claims_recsJ {L : List (List (List PanE))} (h : ∀ c ∈ L, ClaimsOK T c) : ∀ r ∈ recsJ L, r.Claim (tablePhi (T.map IntWave.toCoef)) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  obtain ⟨lev, hl, he⟩ := List.mem_flatten.1 he
  obtain ⟨d, hd, hl⟩ := List.mem_flatten.1 hl
  exact h d hd e (List.mem_flatten.2 ⟨lev, hl, he⟩)

/-- **All that is known of a table**: chunks of any kind in the list `L`, the covering `Tr` up to the level `aT = 2^20 - w`, the rays `l` from there. -/
structure CertY (T : List IntWave) (K : LConst) (L : List (List (List PanE))) (w aT : ℕ) (l : List (ℕ × ℕ)) (Tr : LvT) (R : List Rec) : Prop where
  chunks : ∀ c ∈ L, ClaimsOK T c
  recs : R = recsJ L
  pos : 0 < w
  top : aT = Nat.sub 1048576 w
  rays : raysB K R w l = true
  cov : covB K 0 R Tr 0 aT 0 1572864 0 1572864 = true

/-- **The certificate of a table.** -/
theorem CertY.sorted (hK : K.Is C) (hC : StepBounds (T.map IntWave.toCoef) C) (hG : Good C) (hd : ∀ w ∈ T.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3)
    {L : List (List (List PanE))} {w aT : ℕ} {l : List (ℕ × ℕ)} {Tr : LvT} {R : List Rec} (c : CertY T K L w aT l Tr R) : SortedCert (tablePhi (T.map IntWave.toCoef)) := by
  have hR : ∀ r ∈ R, r.Claim (tablePhi (T.map IntWave.toCoef)) := by
    rw [c.recs]
    exact claims_recsJ c.chunks
  have hcov := c.cov
  rw [c.top] at hcov
  exact sortedCert_of_rays hK hC hG (fun w hw => ⟨(hd w hw).1.trans (by norm_num), (hd w hw).2.trans (by norm_num)⟩) hR c.pos c.rays hcov

/-- Table R of the floor .198. -/
theorem CertY.sorted_R {L : List (List (List PanE))} {w aT : ℕ} {l : List (ℕ × ℕ)} {Tr : LvT} {R : List Rec} (c : CertY W15b198.tableR lR15 L w aT l Tr R) :
    SortedCert W15b198.phiR := c.sorted lR15_is stepBounds_R15 good_R15 grid24_R.deg

/-- Table A of the floor .198. -/
theorem CertY.sorted_A {L : List (List (List PanE))} {w aT : ℕ} {l : List (ℕ × ℕ)} {Tr : LvT} {R : List Rec} (c : CertY W15b198.tableA lA15 L w aT l Tr R) :
    SortedCert W15b198.phiA := c.sorted lA15_is stepBounds_A15 good_A15 grid24_A.deg

/-- **The end**: the certificates of the two tables, from chunks of every kind and rays at the unit triangle, give `ExistsWave 0.198`. -/
theorem existsWave_of_rays (hR : SortedCert W15b198.phiR) (hA : SortedCert W15b198.phiA) : ExistsWave 0.198 := W15b198.existsWave_of_sortedCert hR hA

end

end E99Hoop.Slim.S04
