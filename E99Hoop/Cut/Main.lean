module

public import E99Hoop.Cut.Level
public import E99Hoop.Cut.Path
public import E99Hoop.Cut.Edges
public import E99Hoop.Cut.Entries

@[expose] public section

/-!
# The cut 6: Lemma 3.9 of the text (Lean push HCUT)

Row proposed (the registry holds the reviewed verdict): `FIXR:CUT`, in the form of `Cut/Statement.lean`.

- **`cutLemma : CutLemma`**: in a slab where a unit lattice fits a 1-separated set up to `σ ≤ 1/100` with misfit `m`, and where the Delaunay triangles are admissible, there
  is a level at which the four fields of `IsCut` hold with the error `C (σ ℓ + m / (cb - ca) + 1)`, `C` absolute.
Assembled from `exists_goodLevel` (pigeonhole over levels), `Cut.exists_topPath` (the lattice path), `GoodLevel.edges` (a), `GoodLevel.entries` (c),
`GoodLevel.cover`, `GoodLevel.below` (d).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- **Lemma 3.9 (a good level).** -/
theorem cutLemma : CutLemma := by
  obtain ⟨C₀, h0, H0⟩ := exists_goodLevel
  obtain ⟨C₁, h1, H1⟩ := Cut.GoodLevel.edges
  obtain ⟨C₂, h2, H2⟩ := Cut.GoodLevel.entries
  obtain ⟨C₃, h3, H3⟩ := Cut.GoodLevel.cover
  obtain ⟨C₄, h4, H4⟩ := Cut.GoodLevel.below
  refine ⟨(C₁ + C₂ + C₃ + C₄) * (C₀ + 1), fun Y 𝒯 hs hd z₀ φ ℓ ca cb σ m θ o hℓ hcab hσ0 hσ1 hm hclean hfit => ?_⟩
  obtain ⟨c, hc1, hc2, B, hB, hG⟩ := H0 Y 𝒯 hs hd z₀ φ ℓ ca cb σ m θ o hℓ hcab hσ0 hσ1 hm hclean hfit
  refine ⟨c, hc1, hc2, ?_⟩
  set Q : Cut := ⟨θ, o, z₀, φ, ℓ, σ, c⟩ with hQ
  set μ := m / (cb - ca) with hμ
  have hμ0 : 0 ≤ μ := div_nonneg hm (by linarith)
  have hs0 : 0 ≤ σ * ℓ := mul_nonneg hσ0 (by linarith)
  have hE : ∀ D : ℝ, 0 ≤ D → D ≤ C₁ + C₂ + C₃ + C₄ → D * (σ * ℓ + B.card + 1) ≤ (C₁ + C₂ + C₃ + C₄) * (C₀ + 1) * (σ * ℓ + μ + 1) := by
    intro D hD0 hD
    have e1 : σ * ℓ + B.card + 1 ≤ (C₀ + 1) * (σ * ℓ + μ + 1) := by
      nlinarith [mul_nonneg h0 hs0]
    calc D * (σ * ℓ + B.card + 1) ≤ (C₁ + C₂ + C₃ + C₄) * ((C₀ + 1) * (σ * ℓ + μ + 1)) :=
          mul_le_mul hD e1 (by positivity) (by linarith)
      _ = _ := by ring
  obtain ⟨z, n, hz, -, hcomp⟩ := Q.exists_topPath hℓ
  obtain ⟨I, g, hI, hg, hIg, hn, hlow⟩ := H1 Q Y 𝒯 B hG z n hz hcomp fun j hj => hz.right hj
  have hE1 : C₁ * (B.card + 1) ≤ (C₁ + C₂ + C₃ + C₄) * (C₀ + 1) * (σ * ℓ + μ + 1) := by
    refine le_trans ?_ (hE C₁ h1 (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith) h1
  refine ⟨⟨z, n, hz, I, g, hI, hg, hIg, hn.trans hE1, hlow.trans hE1⟩, fun d hskew hgen => ?_, ?_, ?_⟩
  · classical
    refine (H2 Q Y 𝒯 B hG d hskew hgen _ _ (fun v hv => ?_) (fun v hv => ?_)).trans (add_le_add_right (hE C₂ h2 (by linarith)) _)
    · obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
      exact ⟨hv2, (IsDelaunay.mem_ent.1 hv1).2⟩
    · obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
      exact ⟨hv2, (IsDelaunay.mem_ent.1 hv1).2⟩
  · exact (H3 Q Y 𝒯 B hG).trans (hE C₃ h3 (by linarith))
  · exact (H4 Q Y 𝒯 B hG).trans (hE C₄ h4 (by linarith))

end

end E99Hoop
