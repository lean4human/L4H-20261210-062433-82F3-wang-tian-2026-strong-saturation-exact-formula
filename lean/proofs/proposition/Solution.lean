-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.Graph.Saturation.WangTianStrongSaturationRefutation

open D5.S3.Combinatorics.Graph.Saturation.WangTianStrongSaturationRefutation

-- The two digraph records have the same vertex and arc data.
private theorem wangTianSeparator_iff {n : ℕ}
    (V : Finset (Fin n)) (A : Finset (Arc n))
    (hA : ∀ e ∈ A, e.val.1 ∈ V ∧ e.val.2 ∈ V) (S : Finset (Fin n)) :
    (WangTianTarget.Digraph.mk V A hA).Separator S ↔ (Digraph.mk V A hA).Separator S := by
  unfold WangTianTarget.Digraph.Separator Digraph.Separator
  unfold WangTianTarget.Digraph.Strong Digraph.Strong
  unfold WangTianTarget.Digraph.Dipath Digraph.Dipath
  unfold WangTianTarget.Digraph.Adj Digraph.Adj
  unfold WangTianTarget.Digraph.delete Digraph.delete
  rfl

private theorem wangTianKStrong_iff {n k : ℕ}
    (V : Finset (Fin n)) (A : Finset (Arc n))
    (hA : ∀ e ∈ A, e.val.1 ∈ V ∧ e.val.2 ∈ V) :
    WangTianTarget.KStrong k ⟨V, A, hA⟩ ↔ KStrong k ⟨V, A, hA⟩ := by
  unfold WangTianTarget.KStrong KStrong
  constructor
  · rintro ⟨hne, hk⟩
    let localMin := (WangTianTarget.Digraph.mk V A hA).connectivity hne
    let upstreamMin := (Digraph.mk V A hA).connectivity hne
    refine ⟨hne, ?_⟩
    obtain ⟨S, hS, hcard⟩ := upstreamMin.property.1
    calc
      k ≤ localMin.val := hk
      _ ≤ S.card := localMin.property.2 S ((wangTianSeparator_iff V A hA S).mpr hS)
      _ = upstreamMin.val := hcard
  · rintro ⟨hne, hk⟩
    let localMin := (WangTianTarget.Digraph.mk V A hA).connectivity hne
    let upstreamMin := (Digraph.mk V A hA).connectivity hne
    refine ⟨hne, ?_⟩
    obtain ⟨S, hS, hcard⟩ := localMin.property.1
    calc
      k ≤ upstreamMin.val := hk
      _ ≤ S.card := upstreamMin.property.2 S ((wangTianSeparator_iff V A hA S).mp hS)
      _ = localMin.val := hcard

private theorem wangTianForbidden_iff {n : ℕ} (k : ℕ) (A : Finset (Arc n)) :
    WangTianTarget.Forbidden k A ↔ Forbidden k A := by
  constructor
  · rintro ⟨⟨V, B, hB⟩, hsub, hstrong⟩
    exact ⟨⟨V, B, hB⟩, hsub, (wangTianKStrong_iff V B hB).mp hstrong⟩
  · rintro ⟨⟨V, B, hB⟩, hsub, hstrong⟩
    exact ⟨⟨V, B, hB⟩, hsub, (wangTianKStrong_iff V B hB).mpr hstrong⟩

private theorem wangTianSaturated_iff {n : ℕ} (k : ℕ) (A : Finset (Arc n)) :
    WangTianTarget.Saturated k A ↔ Saturated k A := by
  simp only [WangTianTarget.Saturated, Saturated, WangTianTarget.Free, Free, wangTianForbidden_iff]

-- Attainment and the two domination bounds identify the maxima.
private theorem wangTianExtremum_eq (k n : ℕ) (hk : 1 ≤ k) :
    (WangTianTarget.extremum k n hk).val = (extremum k n hk).val := by
  let a := WangTianTarget.extremum k n hk
  let b := extremum k n hk
  obtain ⟨A, hA, hcardA⟩ := a.property.1
  obtain ⟨B, hB, hcardB⟩ := b.property.1
  change a.val = b.val
  apply Nat.le_antisymm
  · calc
      a.val = A.card := hcardA.symm
      _ ≤ b.val := b.property.2 A ((wangTianSaturated_iff k A).mp hA)
  · calc
      b.val = B.card := hcardB.symm
      _ ≤ a.val := a.property.2 B ((wangTianSaturated_iff k B).mpr hB)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  refine D5.S3.Combinatorics.Graph.Saturation.WangTianStrongSaturationRefutation.result ?_
  intro k hk
  obtain ⟨N, hN⟩ := h k hk
  refine ⟨N, fun n hn => ?_⟩
  rw [← wangTianExtremum_eq k n hk]
  exact hN n hn
