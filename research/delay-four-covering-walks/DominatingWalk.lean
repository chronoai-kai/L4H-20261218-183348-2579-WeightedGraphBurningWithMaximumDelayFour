import WalkCalendar

namespace YuWeightedBurning

/-- A dominating walk needs one extra transmission after its covered positions activate. -/
theorem legal_calendar_of_dominatingWalk {V : Type*} {G : SimpleGraph V}
    {w : V → ℕ} {W m k : ℕ} (f : ℕ → V)
    (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W)
    (dominates : ∀ v, ∃ i < m, f i = v ∨ G.Adj (f i) v)
    (capacity : m ≤ walkCapacity W k) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (k + W) := by
  let S : Calendar V := fun t =>
    some (f (walkCapacity W (k - 1 - t) + (k - 1 - t) / W))
  apply (completes_iff_legal_completes G w (k + W)).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨i, hi, hclose⟩ := dominates v
  obtain ⟨j, hj, hstart, hfinish⟩ := exists_covering_interval W k i (hi.trans_le capacity)
  rw [walkCapacity_succ] at hfinish
  have hreach : ActiveBy G w S k (f i) := by
    let center := walkCapacity W j + j / W
    refine reach_of_center (center := center) steps delay hj ?_ ?_ ?_
    · have flip : k - 1 - (k - 1 - j) = j := by omega
      simp [S, flip, center]
    · dsimp [center]
      omega
    · dsimp [center]
      omega
  rcases hclose with hsame | hedge
  · subst v
    cases hreach with
    | source hs ht => exact .source hs (ht.trans (Nat.le_add_right _ _))
    | transmit hprior e ht => exact .transmit hprior e (ht.trans (Nat.le_add_right _ _))
  · exact .transmit hreach hedge (Nat.add_le_add_left (delay _) _)

theorem delayFour_of_dominating_walk_capacity {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V → ℕ} (hmax : maximumDelay w = 4)
    (f : ℕ → V) (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    {m : ℕ} (dominates : ∀ v, ∃ i < m, f i = v ∨ G.Adj (f i) v)
    (hk : 4 ≤ Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * 4)))
    (capacity : m ≤ walkCapacity 4 (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * 4)) - 4)) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * (maximumDelay w : ℝ)))) := by
  have hdelay (v : V) : w v ≤ 4 := by
    rw [← hmax]
    exact Finset.le_sup (f := w) (Finset.mem_univ v)
  obtain ⟨S, hS, hdone⟩ := legal_calendar_of_dominatingWalk f steps hdelay dominates capacity
  rw [Nat.sub_add_cancel hk] at hdone
  exact ⟨S, hS, by simpa [hmax] using hdone⟩

end YuWeightedBurning
