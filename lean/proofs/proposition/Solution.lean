-- trureturing-ref: 75d35c90d23c9bb5f9d522d802d92a296e35395f
import Target
import D5.S3.Combinatorics.Partitions.LyudogovskiySimplex

open D5.S3.Combinatorics.Partitions.LyudogovskiySimplex

private theorem row_count_mono {a b : YoungDiagram} (h : a ≤ b) :
    a.colLen 0 ≤ b.colLen 0 := by
  by_contra! contrary
  have ha : (b.colLen 0, 0) ∈ a := YoungDiagram.mem_iff_lt_colLen.mpr contrary
  exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp (h ha))

private theorem row_count_step {a b : YoungDiagram} (h : a ≤ b) (hsize : b.card = a.card + 1) :
    b.colLen 0 ≤ a.colLen 0 + 1 := by
  have hd : (b.cells \ a.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset h]
    change b.card - a.card = 1
    omega
  obtain ⟨unique, hu⟩ := Finset.card_eq_one.mp hd
  by_contra! contrary
  let i := a.colLen 0
  have hm (k : ℕ) (hk : k = i ∨ k = i + 1) : (k, 0) ∈ b.cells \ a.cells := by
    apply Finset.mem_sdiff.mpr
    change (k, 0) ∈ b ∧ (k, 0) ∉ a
    rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
    omega
  have h₀ := hm i (Or.inl rfl)
  have h₁ := hm (i + 1) (Or.inr rfl)
  rw [hu, Finset.mem_singleton] at h₀ h₁
  have eq := congrArg Prod.fst (h₀.trans h₁.symm)
  omega

private theorem star_card_le_rows {n : ℕ} (hn : 0 < n)
    (C : Finset (Nat.Partition n)) (X : YoungDiagram)
    (hX : X.card = n - 1) (below : ∀ p ∈ C, X ≤ YoungDiagram.ofPartition p) :
    C.card ≤ X.colLen 0 + 1 := by
  classical
  have differences (p : C) : ∃ c : ℕ × ℕ,
      (YoungDiagram.ofPartition p.val).cells \ X.cells = {c} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_sdiff_of_subset (below p.val p.property)]
    change (YoungDiagram.ofPartition p.val).card - X.card = 1
    rw [YoungDiagram.card_ofPartition, hX]
    omega
  let cell (p : C) := Classical.choose (differences p)
  have cells (p : C) : (YoungDiagram.ofPartition p.val).cells \ X.cells = {cell p} :=
    Classical.choose_spec (differences p)
  have membership (p : C) : cell p ∈ YoungDiagram.ofPartition p.val ∧ cell p ∉ X := by
    have hm : cell p ∈ (YoungDiagram.ofPartition p.val).cells \ X.cells := by rw [cells]; simp
    exact Finset.mem_sdiff.mp hm
  have lower (p : C) {x : ℕ × ℕ} (hx : x ≤ cell p) (different : x ≠ cell p) : x ∈ X := by
    by_contra hbad
    have hmem := (YoungDiagram.ofPartition p.val).isLowerSet hx (membership p).1
    have hd : x ∈ (YoungDiagram.ofPartition p.val).cells \ X.cells := Finset.mem_sdiff.mpr ⟨hmem, hbad⟩
    rw [cells, Finset.mem_singleton] at hd
    exact different hd
  let row (p : C) : Fin (X.colLen 0 + 1) := ⟨(cell p).1, by
    by_contra! hbad
    have hle : (X.colLen 0, 0) ≤ cell p := ⟨by omega, Nat.zero_le _⟩
    have hne : (X.colLen 0, 0) ≠ cell p := fun eq => by
      have e := congrArg Prod.fst eq
      omega
    exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp (lower p hle hne))⟩
  have injective : Function.Injective row := by
    intro p q eq
    have eqRows : (cell p).1 = (cell q).1 := congrArg Fin.val eq
    have eqCells : cell p = cell q := by
      by_contra hd
      rcases le_total (cell p).2 (cell q).2 with hpq | hqp
      · exact (membership p).2 (lower q ⟨eqRows.le, hpq⟩ hd)
      · exact (membership q).2 (lower p ⟨eqRows.ge, hqp⟩ (Ne.symm hd))
    apply Subtype.ext
    apply diagram_injective
    apply YoungDiagram.ext
    rw [single_extension_cells (below p.val p.property) (cells p),
      single_extension_cells (below q.val q.property) (cells q), eqCells]
  simpa using Fintype.card_le_of_injective row injective

private theorem top_card_le_rows {n : ℕ} (C : Finset (Nat.Partition n)) (U : YoungDiagram)
    (hU : U.card = n + 1) (above : ∀ p ∈ C, YoungDiagram.ofPartition p ≤ U) :
    C.card ≤ U.colLen 0 := by
  classical
  have differences (p : C) : ∃ c : ℕ × ℕ, U.cells \ (YoungDiagram.ofPartition p.val).cells = {c} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_sdiff_of_subset (above p.val p.property)]
    change U.card - (YoungDiagram.ofPartition p.val).card = 1
    rw [YoungDiagram.card_ofPartition, hU]
    omega
  let cell (p : C) := Classical.choose (differences p)
  have cells (p : C) : U.cells \ (YoungDiagram.ofPartition p.val).cells = {cell p} :=
    Classical.choose_spec (differences p)
  have membership (p : C) : cell p ∈ U ∧ cell p ∉ YoungDiagram.ofPartition p.val := by
    have hm : cell p ∈ U.cells \ (YoungDiagram.ofPartition p.val).cells := by rw [cells]; simp
    exact Finset.mem_sdiff.mp hm
  have maxCell (p : C) {x : ℕ × ℕ} (hx : x ∈ U) (order : cell p ≤ x) : x = cell p := by
    by_contra different
    have hp : x ∈ YoungDiagram.ofPartition p.val := by
      by_contra hbad
      have hd : x ∈ U.cells \ (YoungDiagram.ofPartition p.val).cells := Finset.mem_sdiff.mpr ⟨hx, hbad⟩
      rw [cells, Finset.mem_singleton] at hd
      exact different hd
    exact (membership p).2 ((YoungDiagram.ofPartition p.val).isLowerSet order hp)
  let row (p : C) : Fin (U.colLen 0) := ⟨(cell p).1, by
    apply YoungDiagram.mem_iff_lt_colLen.mp
    have hle : ((cell p).1, 0) ≤ cell p := ⟨le_rfl, Nat.zero_le _⟩
    exact U.isLowerSet hle (membership p).1⟩
  have injective : Function.Injective row := by
    intro p q eq
    have eqRows : (cell p).1 = (cell q).1 := congrArg Fin.val eq
    have eqCells : cell p = cell q := by
      rcases le_total (cell p).2 (cell q).2 with hpq | hqp
      · exact (maxCell p (membership q).1 ⟨eqRows.le, hpq⟩).symm
      · exact maxCell q (membership p).1 ⟨eqRows.ge, hqp⟩
    apply Subtype.ext
    apply diagram_injective
    apply YoungDiagram.ext
    rw [single_removal_cells (above p.val p.property) (cells p),
      single_removal_cells (above q.val q.property) (cells q), eqCells]
  simpa using Fintype.card_le_of_injective row injective

theorem local_dimension_le_rows {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    localDimension p ≤ (YoungDiagram.ofPartition p).colLen 0 := by
  classical
  apply Finset.sup_le
  intro C hC
  have hp : p ∈ C := (Finset.mem_filter.mp hC).2
  have hc : (graph n).IsClique (C : Set (Nat.Partition n)) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2
  by_cases hsize : 2 ≤ C.card
  · rcases clique_star_or_top hn C hc hsize with ⟨X, hX, below⟩ | ⟨U, hU, above⟩
    · have h₁ := star_card_le_rows hn C X hX below
      have h₂ := row_count_mono (below p hp)
      omega
    · have h₁ := top_card_le_rows C U hU above
      have h₂ := row_count_step (above p hp) (by simpa [YoungDiagram.card_ofPartition] using hU)
      omega
  · omega

private theorem expanded_membership (r extra : ℕ) (x : ℕ × ℕ) :
    x ∈ expandedStaircase r extra ↔ x.1 + x.2 < r ∨ (x.1 = 0 ∧ x.2 < r + extra) := by
  change x ∈ (staircase r).cells ∪ ({0} ×ˢ Finset.range (r + extra)) ↔ _
  rw [Finset.mem_union]
  change x ∈ staircase r ∨ _ ↔ _
  rw [mem_staircase]
  simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range]

private def exposedCell (r extra : ℕ) (i : Fin (r + 1)) : ℕ × ℕ :=
  (i.val, if i.val = 0 then r + extra else r - i.val)

private theorem exposedCell_outside (r extra : ℕ) (i : Fin (r + 1)) :
    exposedCell r extra i ∉ expandedStaircase r extra := by
  rw [expanded_membership]
  have bound := i.isLt
  simp only [exposedCell]
  split_ifs <;> omega

private theorem below_exposedCell {r extra : ℕ} {i : Fin (r + 1)} {x : ℕ × ℕ}
    (order : x ≤ exposedCell r extra i) (different : x ≠ exposedCell r extra i) :
    x ∈ expandedStaircase r extra := by
  rw [expanded_membership]
  have hrow : x.1 ≤ i.val := order.1
  have hcol : x.2 ≤ (exposedCell r extra i).2 := order.2
  have hne : x.1 ≠ i.val ∨ x.2 ≠ (exposedCell r extra i).2 := by
    by_cases h : x.1 = i.val
    · exact Or.inr (fun e => different (Prod.ext h e))
    · exact Or.inl h
  have hi := i.isLt
  dsimp only [exposedCell] at hcol hne
  by_cases h : i.val = 0
  · simp only [h, ite_true] at hcol hne
    omega
  · simp only [h, ite_false] at hcol hne
    omega

private def addExposedCell (r extra : ℕ) (i : Fin (r + 1)) : YoungDiagram where
  cells := insert (exposedCell r extra i) (expandedStaircase r extra).cells
  isLowerSet := by
    intro y x hxy hy
    rcases Finset.mem_insert.mp hy with h | h
    · subst y
      by_cases e : x = exposedCell r extra i
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert.mpr (Or.inr (below_exposedCell hxy e))
    · exact Finset.mem_insert.mpr (Or.inr ((expandedStaircase r extra).isLowerSet hxy h))

private theorem added_card (r extra : ℕ) (i : Fin (r + 1)) :
    (addExposedCell r extra i).card = triangular r + extra + 1 := by
  change (insert (exposedCell r extra i) (expandedStaircase r extra).cells).card = _
  rw [Finset.card_insert_of_notMem (exposedCell_outside r extra i)]
  exact congrArg (· + 1) (expanded_card r extra)

private def exposedPartition (r extra : ℕ) (i : Fin (r + 1)) :
    Nat.Partition (triangular r + extra + 1) :=
  (addExposedCell r extra i).toPartition (added_card r extra i)

private theorem exposedPartition_diagram (r extra : ℕ) (i : Fin (r + 1)) :
    YoungDiagram.ofPartition (exposedPartition r extra i) = addExposedCell r extra i :=
  YoungDiagram.ofPartition_toPartition (added_card r extra i)

private theorem exposedPartition_injective (r extra : ℕ) :
    Function.Injective (exposedPartition r extra) := by
  intro i j eq
  have diagrams := congrArg YoungDiagram.ofPartition eq
  rw [exposedPartition_diagram, exposedPartition_diagram] at diagrams
  have belongs : exposedCell r extra i ∈ (addExposedCell r extra j).cells := by
    rw [← diagrams]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp belongs with eq | bad
  · exact Fin.ext (congrArg Prod.fst eq)
  · exact (exposedCell_outside r extra i bad).elim

private noncomputable def exposedClique (r extra : ℕ) :
    Finset (Nat.Partition (triangular r + extra + 1)) := by
  classical
  exact Finset.univ.image (exposedPartition r extra)

private theorem exposedClique_card (r extra : ℕ) : (exposedClique r extra).card = r + 1 := by
  classical
  simp only [exposedClique, Finset.card_image_of_injective _ (exposedPartition_injective r extra)]
  exact Fintype.card_fin _

private theorem exposedClique_isClique (r extra : ℕ) :
    (graph (triangular r + extra + 1)).IsClique (exposedClique r extra :
      Set (Nat.Partition (triangular r + extra + 1))) := by
  classical
  intro p hp q hq different
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show p ∈ exposedClique r extra from hp)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show q ∈ exposedClique r extra from hq)
  apply (transfer_iff_intersection (by omega) _ _).mpr
  rw [exposedPartition_diagram, exposedPartition_diagram]
  have cellsDiffer : exposedCell r extra i ≠ exposedCell r extra j := by
    intro eq
    exact different (congrArg (exposedPartition r extra) (Fin.ext (congrArg Prod.fst eq)))
  have interCells : (addExposedCell r extra i ⊓ addExposedCell r extra j).cells =
      (expandedStaircase r extra).cells := by
    ext x
    simp only [YoungDiagram.cells_inf, addExposedCell, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hi | hi, hj | hj⟩
      · exact False.elim (cellsDiffer (hi.symm.trans hj))
      · exact hj
      · exact hi
      · exact hi
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  change ((addExposedCell r extra i ⊓ addExposedCell r extra j).cells).card =
    triangular r + extra + 1 - 1
  rw [interCells]
  simpa using expanded_card r extra

private theorem first_exposed_height (r extra : ℕ) (hr : 0 < r) :
    (addExposedCell r extra 0).colLen 0 ≤ r := by
  by_contra! h
  have memCell : (r, 0) ∈ (addExposedCell r extra 0).cells :=
    YoungDiagram.mem_iff_lt_colLen.mpr h
  rcases Finset.mem_insert.mp memCell with eq | memBase
  · have e : r = 0 := congrArg Prod.fst eq
    omega
  · have hbase : (r, 0) ∈ expandedStaircase r extra := memBase
    rw [expanded_membership] at hbase
    simp at hbase
    omega

private theorem all_sizes_realize (r n : ℕ) (hr : 0 < r) (hn : triangular r + 1 ≤ n) :
    ∃ p : Nat.Partition n, localDimension p = r := by
  let extra := n - (triangular r + 1)
  have hsize : n = triangular r + extra + 1 := by dsimp [extra]; omega
  rw [hsize]
  let p := exposedPartition r extra 0
  refine ⟨p, le_antisymm ?_ ?_⟩
  · have bound := local_dimension_le_rows (by omega : 0 < triangular r + extra + 1) p
    rw [exposedPartition_diagram] at bound
    exact bound.trans (first_exposed_height r extra hr)
  · have mem : p ∈ exposedClique r extra := by
      classical
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have lower := clique_le_local _ (exposedClique_isClique r extra) p mem
    rw [exposedClique_card] at lower
    simpa using lower

private theorem realized_between {n : ℕ} (hn : 0 < n) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ∈ Set.range (fun p : Nat.Partition n => localDimension p))
    (hc : c ∈ Set.range (fun p : Nat.Partition n => localDimension p)) :
    b ∈ Set.range (fun p : Nat.Partition n => localDimension p) := by
  classical
  by_cases hb : b = 0
  · have ha0 : a = b := by omega
    rwa [ha0] at ha
  obtain ⟨q, hq⟩ := hc
  have layerExists : (layer c n).Nonempty := by
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  have size := (threshold_result.1 c).2.2
    (show n ∈ {m : ℕ | 0 < m ∧ (layer c m).Nonempty} from ⟨hn, layerExists⟩)
  have mono : triangular b ≤ triangular c := by
    unfold triangular
    exact Nat.div_le_div_right (Nat.mul_le_mul hbc (Nat.succ_le_succ hbc))
  exact all_sizes_realize b n (Nat.pos_of_ne_zero hb) (by omega)

private theorem frozen_cliques_eq (n : ℕ) :
    (by
      classical
      exact (Finset.univ : Finset (Nat.Partition n)).powerset.filter
        (fun s => (s : Set (Nat.Partition n)).Pairwise (fun p q =>
          p ≠ q ∧ ∃ (remaining : Multiset ℕ) (a b : ℕ),
            p.parts = {a + 1} + (if b = 0 then 0 else {b}) + remaining ∧
            q.parts = (if a = 0 then 0 else {a}) + {b + 1} + remaining))) =
      cliques n := by
  classical
  ext C
  simp only [cliques, Finset.mem_filter]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  dsimp only
  intro n hn
  rw [frozen_cliques_eq]
  change ∀ a b c : ℕ, a ≤ b → b ≤ c →
    a ∈ Set.range (fun p : Nat.Partition n => localDimension p) →
    c ∈ Set.range (fun p : Nat.Partition n => localDimension p) →
    b ∈ Set.range (fun p : Nat.Partition n => localDimension p)
  intro a b c hab hbc ha hc
  exact realized_between hn hab hbc ha hc
