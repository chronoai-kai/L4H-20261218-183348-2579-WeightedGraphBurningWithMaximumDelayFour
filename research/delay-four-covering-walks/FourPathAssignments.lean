import WalkCalendar

namespace YuWeightedBurning

private abbrev Sizes := Fin 4 → ℕ

private abbrev total (sizes : Sizes) : ℕ := ∑ side, sizes side

private noncomputable def largest (sizes : Sizes) : Fin 4 :=
  Classical.choose (Finset.exists_max_image Finset.univ sizes Finset.univ_nonempty)

private theorem le_largest (sizes : Sizes) (side : Fin 4) :
    sizes side ≤ sizes (largest sizes) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ sizes Finset.univ_nonempty)).2 side (Finset.mem_univ _)

private def width (j : ℕ) : ℕ := 2 * (j / 4) + 1

private noncomputable def trim (sizes : Sizes) (j : ℕ) : Sizes :=
  Function.update sizes (largest sizes) (sizes (largest sizes) - width j)

private theorem total_le_largest (sizes : Sizes) :
    total sizes ≤ 4 * sizes (largest sizes) := by
  calc
    _ ≤ ∑ _ : Fin 4, sizes (largest sizes) :=
      Finset.sum_le_sum (fun side _ => le_largest sizes side)
    _ = _ := by simp

private theorem total_trim (sizes : Sizes) (j : ℕ) :
    total (trim sizes j) = total sizes - min (width j) (sizes (largest sizes)) := by
  classical
  let side := largest sizes
  let removed := min (width j) (sizes side)
  have perSide (i : Fin 4) :
      sizes i = trim sizes j i + if i = side then removed else 0 := by
    by_cases same : i = side
    · subst i
      simp only [trim, side, Function.update_self, ite_true]
      dsimp [removed, side]
      omega
    · simp [trim, side, same]
  have summed : total sizes = total (trim sizes j) + removed := by
    conv_lhs => rw [show sizes = fun i => trim sizes j i + if i = side then removed else 0
      from funext perSide]
    simp [Finset.sum_add_distrib]
  simpa [removed, side, Nat.add_sub_cancel] using
    (congrArg (fun total => total - removed) summed).symm

private abbrev Assignment (sizes : Sizes) (k : ℕ) : Prop :=
  ∃ center : ℕ → Fin 4 × ℕ, ∀ side i, i < sizes side →
    ∃ j < k, (center j).1 = side ∧
      i ≤ (center j).2 + j / 4 ∧ (center j).2 ≤ i + j / 4

private theorem lift_assignment {sizes : Sizes} {k : ℕ}
    (prior : Assignment (trim sizes k) k) : Assignment sizes (k + 1) := by
  classical
  obtain ⟨oldCenter, oldCovers⟩ := prior
  let side := largest sizes
  let center (j : ℕ) :=
    if j = k then (side, trim sizes k side + k / 4) else oldCenter j
  refine ⟨center, fun part i hi => ?_⟩
  by_cases old : i < trim sizes k part
  · obtain ⟨j, hj, hf, hlo, hhi⟩ := oldCovers part i old
    exact ⟨j, by omega, by simpa [center, Nat.ne_of_lt hj] using ⟨hf, hlo, hhi⟩⟩
  · have equal : part = side := by
      by_contra ne
      exact old (by simpa [trim, side, ne] using hi)
    subst part
    refine ⟨k, by omega, ?_⟩
    simp only [center, ite_true, true_and]
    have hcut : trim sizes k side = sizes side - (2 * (k / 4) + 1) := by
      simp [trim, side, width]
    rw [hcut] at old ⊢
    omega

private theorem singleton_assignment (k : ℕ) (hk : k ≤ 4) (sizes : Sizes)
    (bound : total sizes ≤ k) : Assignment sizes k := by
  induction k generalizing sizes with
  | zero =>
    refine ⟨fun _ => (0, 0), fun side i hi => ?_⟩
    have hle : sizes side ≤ total sizes :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ side)
    omega
  | succ k ih =>
    have hw : width k = 1 := by dsimp [width]; omega
    apply lift_assignment
    apply ih (by omega)
    rw [total_trim, hw]
    have hsum := total_le_largest sizes
    omega

private theorem trim_width_three (j : ℕ) (hj : 4 ≤ j ∧ j < 8) (sizes : Sizes) :
    total (trim sizes j) ≤ max 4 (total sizes - 2) ∧
      total (trim sizes j) ≤ max 6 (total sizes - 3) := by
  have hw : width j = 3 := by dsimp [width]; omega
  have hsum := total_le_largest sizes
  rw [total_trim, hw]
  omega

private theorem four_path_base (sizes : Sizes) (bound : total sizes ≤ 15) :
    Assignment sizes 8 := by
  let s7 := trim sizes 7
  let s6 := trim s7 6
  let s5 := trim s6 5
  let s4 := trim s5 4
  have b7 : total s7 ≤ 12 := by
    have h := (trim_width_three 7 (by decide) sizes).2
    dsimp [s7]
    omega
  have b6 : total s6 ≤ 9 := by
    have h := (trim_width_three 6 (by decide) s7).2
    dsimp [s6]
    omega
  have b5 : total s5 ≤ 6 := by
    have h := (trim_width_three 5 (by decide) s6).2
    dsimp [s5]
    omega
  have b4 : total s4 ≤ 4 := by
    have h := (trim_width_three 4 (by decide) s5).1
    dsimp [s4]
    omega
  exact lift_assignment (lift_assignment (lift_assignment (lift_assignment
    (singleton_assignment 4 le_rfl s4 b4))))

private theorem trim_preserves_spare {k : ℕ} (late : 8 ≤ k) (sizes : Sizes)
    (budget : total sizes < walkCapacity 4 (k + 1)) :
    total (trim sizes k) < walkCapacity 4 k := by
  rw [walkCapacity_succ] at budget
  rw [total_trim]
  change total sizes < walkCapacity 4 k + width k at budget
  by_cases full : width k ≤ sizes (largest sizes)
  · rw [min_eq_left full]
    have prev := walkCapacity_succ 4 (k - 1)
    have hk : k - 1 + 1 = k := by omega
    rw [hk] at prev
    omega
  rw [min_eq_right (Nat.le_of_not_ge full)]
  let q := k / 4
  have qBig : 2 ≤ q := by dsimp [q]; omega
  have small : sizes (largest sizes) ≤ 2 * q := by
    dsimp [width] at full
    omega
  have hsum := total_le_largest sizes
  have hcap : 4 * q ^ 2 ≤ walkCapacity 4 k := by
    have hqk : 4 * q ≤ k := by dsimp [q]; omega
    have hsquared := (Nat.pow_le_pow_left hqk 2).trans
      (sq_le_weighted_walkCapacity (by decide : 0 < 4) k)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    exact (show 4 * (4 * q ^ 2) = (4 * q) ^ 2 by ring).le.trans hsquared
  have product := Nat.mul_le_mul_right (4 * q) qBig
  have enough : 6 * q + 1 ≤ 4 * q ^ 2 := by nlinarith only [product, qBig]
  omega

private theorem four_path_assignment (extra : ℕ) (sizes : Sizes)
    (budget : total sizes < walkCapacity 4 (8 + extra)) :
    Assignment sizes (8 + extra) := by
  induction extra generalizing sizes with
  | zero =>
    apply four_path_base
    change total sizes < walkCapacity 4 8 at budget
    have h : walkCapacity 4 8 = 16 := by decide
    omega
  | succ extra ih =>
    change Assignment sizes ((8 + extra) + 1)
    apply lift_assignment
    exact ih (trim sizes (8 + extra))
      (trim_preserves_spare (by omega) sizes budget)

/-- Four walks fit the available starts once there are at least eight rounds
and the sum of their lengths in vertices leaves one spare position. -/
theorem delay_four_of_four_walks {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {k : ℕ} (late : 8 ≤ k) (walk : Fin 4 → ℕ → V)
    (steps : ∀ side i, walk side i = walk side (i + 1) ∨ G.Adj (walk side i) (walk side (i + 1)))
    (delays : ∀ v, w v ≤ 4) (sizes : Fin 4 → ℕ)
    (covers : ∀ v, ∃ side i, i < sizes side ∧ walk side i = v)
    (budget : ∑ side, sizes side < walkCapacity 4 k) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  have hk : 8 + (k - 8) = k := by omega
  obtain ⟨center, covered⟩ := four_path_assignment (k - 8) sizes (by rwa [hk])
  let S : Calendar V := fun t =>
    let pt := center (k - 1 - t)
    if t < k then some (walk pt.1 pt.2) else none
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨side, i, hi, rfl⟩ := covers v
  obtain ⟨j, hj, sameSide, lower, upper⟩ := covered side i hi
  rw [hk] at hj
  refine reach_of_center (steps side) delays hj ?_ lower upper
  have flip : k - 1 - (k - 1 - j) = j := by omega
  have inTime : k - 1 - j < k := by omega
  simp [S, flip, inTime, sameSide]

private theorem four_path_budget {n k : ℕ} (bound : 4 * n ≤ k ^ 2)
    (nonsquare : ∀ q : ℕ, n ≠ 4 * q ^ 2) : n < walkCapacity 4 k := by
  have weighted := sq_le_weighted_walkCapacity (by decide : 0 < 4) k
  by_contra! full
  have reverse := Nat.mul_le_mul_left 4 full
  have eq : 4 * n = k ^ 2 := by omega
  have capEq : 4 * walkCapacity 4 k = k ^ 2 := by omega
  let r := k % 4
  have remLt : r < 4 := Nat.mod_lt _ (by decide)
  have remEq : r ^ 2 = 4 * r := by
    have h := walkCapacity_identity (by decide : 0 < 4) k
    change 4 * walkCapacity 4 k + r ^ 2 = k ^ 2 + 4 * r at h
    omega
  have rz : r = 0 := by
    by_contra hn
    have rPos : 1 ≤ r := by omega
    have product := Nat.mul_le_mul_right r (show r + 1 ≤ 4 by omega)
    nlinarith only [rPos, remEq, product]
  have hk : k = 4 * (k / 4) := by dsimp [r] at rz; omega
  apply nonsquare (k / 4)
  rw [hk] at eq
  nlinarith only [eq]

/-- With maximum delay four, four disjoint covering paths meet the proposed
deadline at orders at least thirteen outside the family of four times a square. -/
theorem delay_four_of_four_disjoint_paths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (delay : maximumDelay w = 4) (order : 13 ≤ Fintype.card V)
    (nonsquare : ∀ q : ℕ, Fintype.card V ≠ 4 * q ^ 2)
    {a b : Fin 4 → V} (path : ∀ side, G.Walk (a side) (b side))
    (simple : ∀ side, (path side).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support)
    (covers : ∀ v, ∃ side, v ∈ (path side).support) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)⌉₊ := by
  classical
  rw [delay]
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 4)⌉₊
  let supports (i : Fin 4) := (path i).support.toFinset
  have pairwise : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint supports := by
    intro i _ j _ ne
    simpa [supports, Finset.disjoint_left] using disjoint i j ne
  have lengths : ∑ i, ((path i).length + 1) ≤ Fintype.card V := by
    have total := Finset.card_le_univ (Finset.univ.biUnion supports)
    rw [Finset.card_biUnion pairwise] at total
    simpa [supports, List.toFinset_card_of_nodup (simple _).support_nodup] using total
  have sqrtLe : Real.sqrt ((Fintype.card V : ℝ) * 4) ≤ k := Nat.le_ceil _
  have square := Real.sq_sqrt (show 0 ≤ (Fintype.card V : ℝ) * 4 by positivity)
  have nLe : 4 * Fintype.card V ≤ k ^ 2 := by
    exact_mod_cast (show 4 * (Fintype.card V : ℝ) ≤ (k : ℝ) ^ 2 by
      nlinarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * 4)])
  have late : 8 ≤ k := by
    by_contra! small
    have smallSquare := Nat.pow_le_pow_left (show k ≤ 7 by omega) 2
    omega
  have spend : ∑ i, ((path i).length + 1) < walkCapacity 4 k :=
    lengths.trans_lt (four_path_budget nLe nonsquare)
  change ∃ S : Calendar V, Legal G w S ∧ Completes G w S k
  refine delay_four_of_four_walks late (fun side => (path side).getVert)
    ?_ ?_ (fun side => (path side).length + 1) ?_ spend
  · intro side i
    by_cases hi : i < (path side).length
    · exact Or.inr ((path side).adj_getVert_succ hi)
    · exact Or.inl (((path side).getVert_of_length_le (i := i) (by omega)).trans
        ((path side).getVert_of_length_le (i := i + 1) (by omega)).symm)
  · intro v
    rw [← delay]
    exact Finset.le_sup (f := w) (Finset.mem_univ v)
  · intro v
    obtain ⟨side, present⟩ := covers v
    refine ⟨side, (path side).support.idxOf v, ?_, (path side).getVert_support_idxOf present⟩
    simpa only [SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr present

end YuWeightedBurning

#print axioms YuWeightedBurning.delay_four_of_four_walks
#print axioms YuWeightedBurning.delay_four_of_four_disjoint_paths
