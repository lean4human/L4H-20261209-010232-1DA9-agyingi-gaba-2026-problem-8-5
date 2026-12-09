import Target

universe u

open scoped NNReal

/-- Every point has a copower, with the truncated subtraction distance formula. -/
private theorem copower_exists {L : Type u} {d : L → L → ℝ≥0} {D : ℝ≥0}
    (bound : ∀ x y, d x y ≤ D) (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (diagonal : ∀ x, d x x = 0)
    (hyperconvex : AgyingiGaba85.QHyperconvex d) (x : L) (r : ℝ≥0) :
    ∃ a : L, ∀ y, d a y = d x y - r := by
  let S : Set (L × ℝ≥0 × ℝ≥0) := insert (x, r, 0)
    (Set.range (fun y : L => (y, D, d x y - r)))
  obtain ⟨a, ha⟩ := hyperconvex S (by
    intro p hp q hq
    rcases hp with hp | ⟨v, hv⟩
    · subst p
      rcases hq with hq | ⟨y, hy⟩
      · subst q
        rw [diagonal]
        exact zero_le
      · subst q
        exact le_add_tsub
    · subst p
      exact (bound v q.1).trans (le_add_of_nonneg_right zero_le))
  refine ⟨a, fun y => le_antisymm (ha _ (Or.inr ⟨y, rfl⟩)).2 ?_⟩
  have hxa : d x a ≤ r := (ha _ (Or.inl rfl)).1
  apply tsub_le_iff_right.mpr
  calc
    d x y ≤ d x a + d a y := triangle x a y
    _ ≤ r + d a y := add_le_add hxa le_rfl
    _ = d a y + r := add_comm _ _

private theorem reverse_hyperconvex {L : Type u} {d : L → L → ℝ≥0}
    (h : AgyingiGaba85.QHyperconvex d) :
    AgyingiGaba85.QHyperconvex (fun x y => d y x) := by
  intro S compat
  let swap : L × ℝ≥0 × ℝ≥0 → L × ℝ≥0 × ℝ≥0 := fun p => (p.1, p.2.2, p.2.1)
  obtain ⟨z, hz⟩ := h (swap '' S) (by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact (compat q hq p hp).trans (le_of_eq (add_comm _ _)))
  exact ⟨z, fun p hp => ⟨(hz (swap p) ⟨p, hp, rfl⟩).2, (hz (swap p) ⟨p, hp, rfl⟩).1⟩⟩

private theorem action_of_realizable {L : Type u} [CompleteLattice L]
    (h : AgyingiGaba85.Realizable L) : AgyingiGaba85.HasAction L := by
  classical
  obtain ⟨d, D, bound, triangle, zero_iff, hyperconvex⟩ := h
  have diagonal (x : L) : d x x = 0 := (zero_iff x x).mpr le_rfl
  choose F hF using fun r x => copower_exists bound triangle diagonal hyperconvex x r
  have cut (r : ℝ≥0) (x y : L) : F r x ≤ y ↔ d x y ≤ r := by
    rw [← zero_iff, hF]
    exact tsub_eq_zero_iff_le
  refine ⟨F, D, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply le_antisymm
    · exact (cut 0 x x).mpr (le_of_eq (diagonal x))
    · exact (zero_iff _ _).mp (le_zero_iff.mp ((cut 0 x (F 0 x)).mp le_rfl))
  · intro x
    exact le_antisymm ((cut D x ⊥).mpr (bound _ _)) bot_le
  · intro r s x
    have mul_cut (y : L) : F (r + s) x ≤ y ↔ F r (F s x) ≤ y := by
      rw [cut, cut, hF]
      exact (tsub_le_iff_right : d x y - s ≤ r ↔ d x y ≤ r + s).symm
    exact le_antisymm ((mul_cut _).mpr le_rfl) ((mul_cut _).mp le_rfl)
  · intro r
    let d' : L → L → ℝ≥0 := fun x y => d y x
    choose G hG using fun y => copower_exists (d := d') (fun x y => bound y x)
      (fun x y z => (triangle z y x).trans (le_of_eq (add_comm _ _)))
      diagonal (reverse_hyperconvex hyperconvex) y r
    refine ⟨G, fun x y => (cut r x y).trans ?_⟩
    rw [← zero_iff]
    change d x y ≤ r ↔ d' (G y) x = 0
    rw [hG]
    exact tsub_eq_zero_iff_le.symm
  · intro r x
    apply le_antisymm
    · apply (cut r x _).mpr
      by_contra! hn
      obtain ⟨t, ht, htd⟩ := exists_between hn
      exact htd.not_ge ((cut t x _).mp (le_sSup ⟨t, ht, rfl⟩))
    · apply sSup_le
      rintro _ ⟨t, ht, rfl⟩
      exact (cut t x (F r x)).mpr (((cut r x (F r x)).mp le_rfl).trans ht.le)

private theorem realizable_of_action {L : Type u} [CompleteLattice L]
    (h : AgyingiGaba85.HasAction L) : AgyingiGaba85.Realizable L := by
  obtain ⟨F, D, identity, bound, compose, adjoints, right_limit⟩ := h
  let radii (x y : L) : Set ℝ≥0 := {r | F r x ≤ y}
  have mem_D (x y : L) : D ∈ radii x y := by
    change F D x ≤ y
    rw [bound]
    exact bot_le
  have radius_antitone (x : L) : Antitone (fun r => F r x) := by
    intro r t hrt
    rcases hrt.eq_or_lt with rfl | hrt
    · exact le_rfl
    · change F t x ≤ F r x
      rw [right_limit r x]
      exact le_sSup ⟨t, hrt, rfl⟩
  let d (x y : L) : ℝ≥0 := sInf (radii x y)
  have cut (x y : L) (r : ℝ≥0) : d x y ≤ r ↔ F r x ≤ y := by
    refine ⟨?_, fun h => csInf_le (OrderBot.bddBelow _) h⟩
    intro hr
    rw [right_limit r x]
    apply sSup_le
    rintro _ ⟨t, ht, rfl⟩
    have hex : ∃ s ∈ radii x y, s < t := by
      by_contra! hn
      have htd : t ≤ d x y := le_csInf ⟨D, mem_D x y⟩ hn
      exact ht.not_ge (htd.trans hr)
    obtain ⟨s, hs, hst⟩ := hex
    exact (radius_antitone x hst.le).trans hs
  refine ⟨d, D, fun x y => (cut x y D).mpr (mem_D x y), ?_, ?_, ?_⟩
  · intro x y z
    have hxy : F (d x y) x ≤ y := (cut x y (d x y)).mp le_rfl
    have hyz : F (d y z) y ≤ z := (cut y z (d y z)).mp le_rfl
    obtain ⟨G, adj⟩ := adjoints (d y z)
    apply (cut x z _).mpr
    rw [add_comm, compose]
    exact (adj.monotone_l hxy).trans hyz
  · intro x y
    rw [← le_zero_iff, cut, identity]
  · intro S compat
    let points : Set L := (fun p : L × ℝ≥0 × ℝ≥0 => F p.2.1 p.1) '' S
    refine ⟨sSup points, fun p hp => ⟨?_, ?_⟩⟩
    · exact (cut p.1 _ p.2.1).mpr (le_sSup ⟨p, hp, rfl⟩)
    · obtain ⟨G, adj⟩ := adjoints p.2.2
      apply (cut _ p.1 p.2.2).mpr
      apply (adj _ _).mpr
      apply sSup_le
      rintro _ ⟨q, hq, rfl⟩
      apply (adj _ _).mp
      rw [← compose, add_comm]
      exact (cut q.1 p.1 _).mp (compat q hq p hp)

/-- The action laws characterize all realizable complete lattices. -/
theorem wishpool_solution : wishpool_target_prop :=
  fun _ _ => ⟨action_of_realizable, realizable_of_action⟩
