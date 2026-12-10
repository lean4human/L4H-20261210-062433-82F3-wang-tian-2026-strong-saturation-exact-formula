import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-- An ordered pair with distinct endpoints. Opposite arcs are independent. -/
abbrev WangTianTarget.Arc (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- A vertex subset and an arbitrary arc subset, retaining isolated vertices. -/
structure WangTianTarget.Digraph (n : ℕ) where
  vertices : Finset (Fin n)
  arcs : Finset (WangTianTarget.Arc n)
  endpoints : ∀ e ∈ arcs, e.val.1 ∈ vertices ∧ e.val.2 ∈ vertices

def WangTianTarget.Digraph.Adj {n : ℕ} (H : WangTianTarget.Digraph n) (a b : Fin n) : Prop :=
  ∃ e ∈ H.arcs, e.val = (a, b)

/-- The list starts at a, ends at b, has no repeated vertices and uses directed arcs. -/
def WangTianTarget.Digraph.Dipath {n : ℕ} (H : WangTianTarget.Digraph n) (a b : Fin n) : Prop :=
  ∃ l : List (Fin n), (a :: l).Nodup ∧
    (∀ v ∈ a :: l, v ∈ H.vertices) ∧ List.IsChain H.Adj (a :: l) ∧
    (a :: l).getLast (List.cons_ne_nil _ _) = b

def WangTianTarget.Digraph.Strong {n : ℕ} (H : WangTianTarget.Digraph n) : Prop :=
  ∀ a ∈ H.vertices, ∀ b ∈ H.vertices, a ≠ b → H.Dipath a b

def WangTianTarget.Digraph.delete {n : ℕ} (H : WangTianTarget.Digraph n) (S : Finset (Fin n)) : WangTianTarget.Digraph n where
  vertices := H.vertices \ S
  arcs := H.arcs.filter (fun e => e.val.1 ∉ S ∧ e.val.2 ∉ S)
  endpoints := by
    intro e he
    obtain ⟨he, ha, hb⟩ := Finset.mem_filter.mp he
    exact ⟨Finset.mem_sdiff.mpr ⟨(H.endpoints e he).1, ha⟩,
      Finset.mem_sdiff.mpr ⟨(H.endpoints e he).2, hb⟩⟩

/-- Trivial means exactly one vertex, even though pairwise reachability is then vacuous. -/
def WangTianTarget.Digraph.Separator {n : ℕ} (H : WangTianTarget.Digraph n) (S : Finset (Fin n)) : Prop :=
  S ⊆ H.vertices ∧ (¬ (H.delete S).Strong ∨ (H.delete S).vertices.card = 1)

noncomputable def WangTianTarget.Digraph.separatorCards {n : ℕ} (H : WangTianTarget.Digraph n) : Finset ℕ := by
  classical
  exact ((H.vertices.powerset).filter H.Separator).image Finset.card

private theorem WangTianTarget.erase_separator {n : ℕ} (H : WangTianTarget.Digraph n) {u : Fin n}
    (hu : u ∈ H.vertices) : H.Separator (H.vertices.erase u) := by
  refine ⟨Finset.erase_subset _ _, Or.inr ?_⟩
  simp [WangTianTarget.Digraph.delete, Finset.sdiff_erase_self hu]

private theorem WangTianTarget.separatorCards_nonempty {n : ℕ} (H : WangTianTarget.Digraph n)
    (hne : H.vertices.Nonempty) : H.separatorCards.Nonempty := by
  classical
  obtain ⟨u, hu⟩ := hne
  refine ⟨(H.vertices.erase u).card, Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _),
    WangTianTarget.erase_separator H hu⟩

/-- The actual minimum separator size, with attainment and domination retained. -/
noncomputable def WangTianTarget.Digraph.connectivity {n : ℕ} (H : WangTianTarget.Digraph n) (hne : H.vertices.Nonempty) :
    {m : ℕ // (∃ S, H.Separator S ∧ S.card = m) ∧
      ∀ S, H.Separator S → m ≤ S.card} := by
  classical
  let m := H.separatorCards.min' (WangTianTarget.separatorCards_nonempty H hne)
  refine ⟨m, ?_, ?_⟩
  · obtain ⟨S, hS, hm⟩ := Finset.mem_image.mp
      (Finset.min'_mem H.separatorCards (WangTianTarget.separatorCards_nonempty H hne))
    exact ⟨S, (Finset.mem_filter.mp hS).2, hm⟩
  · intro S hS
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨S,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS⟩, rfl⟩

/-- Positive strong connectivity requires a nonempty vertex set. -/
def WangTianTarget.KStrong {n : ℕ} (k : ℕ) (H : WangTianTarget.Digraph n) : Prop :=
  ∃ hne : H.vertices.Nonempty, k ≤ (H.connectivity hne).val

private theorem WangTianTarget.kstrong_order {n k : ℕ} (H : WangTianTarget.Digraph n) (h : WangTianTarget.KStrong k H) :
    k + 1 ≤ H.vertices.card := by
  obtain ⟨hne, hk⟩ := h
  let u := Classical.choose hne
  have hu : u ∈ H.vertices := Classical.choose_spec hne
  have hm := (H.connectivity hne).property.2 _ (WangTianTarget.erase_separator H hu)
  have hc := Finset.card_erase_lt_of_mem hu
  omega

/-- Subgraphs range independently over vertex subsets and arc subsets. -/
def WangTianTarget.Forbidden {n : ℕ} (k : ℕ) (A : Finset (WangTianTarget.Arc n)) : Prop :=
  ∃ H : WangTianTarget.Digraph n, H.arcs ⊆ A ∧ WangTianTarget.KStrong k H

def WangTianTarget.Free {n : ℕ} (k : ℕ) (A : Finset (WangTianTarget.Arc n)) : Prop := ¬ WangTianTarget.Forbidden k A

def WangTianTarget.Saturated {n : ℕ} (k : ℕ) (A : Finset (WangTianTarget.Arc n)) : Prop :=
  WangTianTarget.Free k A ∧ ∀ e : WangTianTarget.Arc n, e ∉ A → WangTianTarget.Forbidden k (insert e A)

private theorem WangTianTarget.free_small {n k : ℕ} (hn : n ≤ k) (A : Finset (WangTianTarget.Arc n)) :
    WangTianTarget.Free k A := by
  rintro ⟨H, _, hH⟩
  have hs := WangTianTarget.kstrong_order H hH
  have hc : H.vertices.card ≤ n := by
    simpa using Finset.card_le_univ H.vertices
  omega

private theorem WangTianTarget.empty_free {n k : ℕ} (hk : 1 ≤ k) : WangTianTarget.Free k (∅ : Finset (WangTianTarget.Arc n)) := by
  classical
  rintro ⟨H, hA, hK⟩
  have hArc : H.arcs = ∅ := Finset.subset_empty.mp hA
  obtain ⟨hne, hK⟩ := hK
  have horder := WangTianTarget.kstrong_order H ⟨hne, hK⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < H.vertices.card)
  have hsep : H.Separator ∅ := by
    refine ⟨Finset.empty_subset _, Or.inl ?_⟩
    intro hs
    obtain ⟨l, _, _, hchain, hlast⟩ := hs a (by simpa [WangTianTarget.Digraph.delete] using ha)
      b (by simpa [WangTianTarget.Digraph.delete] using hb) hab
    have hr := List.relationReflTransGen_of_exists_isChain_cons l hchain hlast
    have heq : b = a := Relation.reflTransGen_iff_eq (fun v hv => by
      obtain ⟨e, he, _⟩ := hv
      simpa [WangTianTarget.Digraph.delete, hArc] using he) |>.mp hr
    exact hab heq.symm
  have hm := (H.connectivity hne).property.2 ∅ hsep
  simp only [Finset.card_empty] at hm
  omega

/-- A maximum-cardinality free arc set is saturated. Small complete digraphs
are handled explicitly, including the zero-vertex complete digraph. -/
private theorem WangTianTarget.saturated_exists (k n : ℕ) (hk : 1 ≤ k) :
    ∃ A : Finset (WangTianTarget.Arc n), WangTianTarget.Saturated k A := by
  classical
  by_cases hn : n ≤ k
  · refine ⟨Finset.univ, WangTianTarget.free_small hn _, ?_⟩
    intro e he
    exact False.elim (he (Finset.mem_univ e))
  let family := (Finset.univ : Finset (WangTianTarget.Arc n)).powerset.filter (WangTianTarget.Free k)
  have hne : family.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨?_, WangTianTarget.empty_free hk⟩⟩
    exact Finset.mem_powerset.mpr (Finset.empty_subset _)
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image family Finset.card hne
  refine ⟨A, (Finset.mem_filter.mp hA).2, ?_⟩
  intro e he
  by_contra hfree
  have hmem : insert e A ∈ family :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hfree⟩
  have hle := hmax _ hmem
  rw [Finset.card_insert_of_notMem he] at hle
  omega

noncomputable def WangTianTarget.saturatedFamily (k n : ℕ) : Finset (Finset (WangTianTarget.Arc n)) := by
  classical
  exact (Finset.univ : Finset (WangTianTarget.Arc n)).powerset.filter (WangTianTarget.Saturated k)

private theorem WangTianTarget.saturatedFamily_nonempty (k n : ℕ) (hk : 1 ≤ k) :
    (WangTianTarget.saturatedFamily k n).Nonempty := by
  classical
  obtain ⟨A, hA⟩ := WangTianTarget.saturated_exists k n hk
  exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hA⟩⟩

/-- The maximum comes with a saturating witness and an upper bound for every saturated host. -/
noncomputable def WangTianTarget.extremum (k n : ℕ) (hk : 1 ≤ k) :
    {m : ℕ // (∃ A : Finset (WangTianTarget.Arc n), WangTianTarget.Saturated k A ∧ A.card = m) ∧
      ∀ B : Finset (WangTianTarget.Arc n), WangTianTarget.Saturated k B → B.card ≤ m} := by
  classical
  let counts := (WangTianTarget.saturatedFamily k n).image Finset.card
  have hne : counts.Nonempty := (WangTianTarget.saturatedFamily_nonempty k n hk).image Finset.card
  refine ⟨counts.max' hne, ?_, ?_⟩
  · obtain ⟨A, hA, hcard⟩ := Finset.mem_image.mp (counts.max'_mem hne)
    exact ⟨A, (Finset.mem_filter.mp hA).2, hcard⟩
  · intro B hB
    apply counts.le_max'
    exact Finset.mem_image.mpr ⟨B,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hB⟩, rfl⟩

/-- The full unrestricted eventual equality, with every division and subtraction in Q. -/
def wishpool_target_prop : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((WangTianTarget.extremum k n hk).val : ℚ) =
      ((3 : ℚ) / 2) * ((k : ℚ) - (4 : ℚ) / 3) * ((n : ℚ) - (k : ℚ) + 1) +
        (Nat.choose n 2 : ℚ)
