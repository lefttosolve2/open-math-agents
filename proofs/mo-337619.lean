import OMAStatements.S_mo_337619

open scoped BigOperators
open OMA.S_mo_337619

private theorem sum_option_indicator {V M : Type*} [DecidableEq V] [AddCommMonoid M]
    (s : Finset V) (b : Option V) (w : M) :
    (∑ v ∈ s, if b = some v then w else 0) =
      match b with
      | none => 0
      | some v => if v ∈ s then w else 0 := by
  cases b <;> simp

private theorem envelope_iff_mul {x y z : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    envelope x y z ↔ z = x * y := by
  unfold envelope
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals
    constructor
    · rintro ⟨h0, hx, hy, hxy⟩
      linarith
    · rintro rfl
      norm_num

private theorem row_eq_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) (hb : ∀ v, x v = 0 ∨ x v = 1) (hs : ∑ v, x v ≤ 1) :
    ∃ b : Option V, ∀ v, x v = if b = some v then 1 else 0 := by
  classical
  by_cases he : ∃ v, x v = 1
  · obtain ⟨u, hu⟩ := he
    refine ⟨some u, fun v => ?_⟩
    by_cases huv : u = v
    · simpa [huv] using hu
    · simp only [Option.some.injEq, if_neg huv]
      rcases hb v with h | hv
      · exact h
      · have hnonneg (w : V) : 0 ≤ x w := by
          rcases hb w with hw | hw <;> simp [hw]
        have htwo : (∑ w ∈ ({u, v} : Finset V), x w) ≤ ∑ w, x w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => hnonneg w)
        have hbad : (1 : ℝ) + 1 ≤ 1 := by
          simpa [Finset.sum_pair huv, hu, hv] using htwo.trans hs
        norm_num at hbad
  · refine ⟨none, fun v => ?_⟩
    simpa using (hb v).resolve_right (fun hv => he ⟨v, hv⟩)

private theorem vertexLoad_indicator {H V : Type*} [Fintype H] [DecidableEq V]
    (vc : H → ℝ) (a : H → Option V) (v : V) :
    (∑ h, vc h * (if a h = some v then 1 else 0)) = vertexLoad vc a v := by
  unfold vertexLoad
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs <;> simp

private theorem linkLoad_indicator {H V : Type*} [Fintype H] [DecidableEq V]
    (lc : H → H → ℝ) (a : H → Option V) (u v : V) :
    (∑ h, ∑ k, lc h k * ((if a h = some u then 1 else 0) *
      (if a k = some v then 1 else 0))) = linkLoad lc a u v := by
  unfold linkLoad
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hh : a h = some u <;> by_cases hk : a k = some v <;> simp [hh, hk]

private theorem feasible_iff_linearFeasible {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V]
    (vc : H → ℝ) (lc : H → H → ℝ) (vd : V → ℝ) (ld : V → V → ℝ) (links : Finset (V × V)) :
    (∃ a, feasible vc lc vd ld links a) ↔ ∃ x z, linearFeasible vc lc vd ld links x z := by
  constructor
  · rintro ⟨a, hv, hl⟩
    let x (h : H) (v : V) : ℝ := if a h = some v then 1 else 0
    let z (h k : H) (u v : V) : ℝ := x h u * x k v
    have hb (h : H) (v : V) : x h v = 0 ∨ x h v = 1 := by
      dsimp [x]
      split_ifs <;> simp
    refine ⟨x, z, ⟨hb, ?_⟩, ?_, ?_, ?_⟩
    · intro h
      dsimp [x]
      rw [sum_option_indicator]
      cases a h <;> simp
    · intro h k u v _
      exact (envelope_iff_mul (hb h u) (hb k v)).2 rfl
    · intro v
      simpa only [x, vertexLoad_indicator] using hv v
    · intro u v huv
      simpa only [z, x, linkLoad_indicator] using hl u v huv
  · rintro ⟨x, z, ⟨hb, hs⟩, he, hv, hl⟩
    choose a ha using fun h => row_eq_indicator (x h) (hb h) (hs h)
    refine ⟨a, ?_, ?_⟩
    · intro v
      simpa only [ha, vertexLoad_indicator] using hv v
    · intro u v huv
      have hz (h k : H) : z h k u v = x h u * x k v :=
        (envelope_iff_mul (hb h u) (hb k v)).1 (he h k u v huv)
      simpa only [hz, ha, linkLoad_indicator] using hl u v huv

private theorem finite_slack {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ε, hε, hle⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    refine ⟨min (g i) ε, lt_min (hg i (Finset.mem_insert_self _ _)) hε, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle j hj)

private theorem strictFeasible_iff_linearFeasible {H V : Type*} [Fintype H] [Fintype V]
    [DecidableEq V] (vc : H → ℝ) (lc : H → H → ℝ) (vd : V → ℝ) (ld : V → V → ℝ)
    (links : Finset (V × V)) :
    (∃ a, strictFeasible vc lc vd ld links a) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ x z,
        linearFeasible vc lc (fun v => vd v + ε) (fun u v => ld u v + ε) links x z := by
  constructor
  · rintro ⟨a, hv, hl⟩
    obtain ⟨εv, hεv, hle_v⟩ := finite_slack Finset.univ (fun v => vertexLoad vc a v - vd v)
      (fun v _ => sub_pos.mpr (hv v))
    obtain ⟨εl, hεl, hle_l⟩ := finite_slack links
      (fun p => linkLoad lc a p.1 p.2 - ld p.1 p.2)
      (fun p hp => sub_pos.mpr (hl p.1 p.2 hp))
    let ε := min εv εl
    refine ⟨ε, lt_min hεv hεl, (feasible_iff_linearFeasible vc lc _ _ links).1 ⟨a, ?_, ?_⟩⟩
    · intro v
      have h := (min_le_left εv εl).trans (hle_v v (Finset.mem_univ _))
      change vd v + min εv εl ≤ vertexLoad vc a v
      linarith
    · intro u v huv
      have h := (min_le_right εv εl).trans (hle_l (u, v) huv)
      change ld u v + min εv εl ≤ linkLoad lc a u v
      linarith
  · rintro ⟨ε, hε, hlin⟩
    obtain ⟨a, hv, hl⟩ := (feasible_iff_linearFeasible vc lc _ _ links).2 hlin
    refine ⟨a, ?_, ?_⟩
    · intro v
      exact (lt_add_of_pos_right (vd v) hε).trans_le (hv v)
    · intro u v huv
      exact (lt_add_of_pos_right (ld u v) hε).trans_le (hl u v huv)

private theorem ite_capacity_le {p q : Prop} [Decidable p] [Decidable q]
    {w : ℝ} (hw : 0 ≤ w) (h : p → q) :
    (if p then w else 0) ≤ if q then w else 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h hp)]
  · by_cases hq : q <;> simp [hp, hq, hw]

private theorem branch_bounds {H V : Type*} [Fintype H] [DecidableEq V]
    (vc : H → ℝ) (lc : H → H → ℝ) (vd : V → ℝ) (ld : V → V → ℝ)
    (links : Finset (V × V)) (menu : H → Finset V) (a : H → Option V)
    (hvc : ∀ h, 0 ≤ vc h) (hlc : ∀ h k, 0 ≤ lc h k)
    (hmenu : ∀ h v, a h = some v → v ∈ menu h) (ha : feasible vc lc vd ld links a) :
    (∀ v, vd v ≤ vertexUpper vc menu v) ∧
    (∀ u v, (u, v) ∈ links → ld u v ≤ linkUpper lc menu u v) ∧
    (∀ S : Finset V, (∑ v ∈ S, vd v) ≤ groupUpper vc menu S) := by
  obtain ⟨hv, hl⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · intro v
    refine (hv v).trans ?_
    exact Finset.sum_le_sum fun h _ => ite_capacity_le (hvc h) (hmenu h v)
  · intro u v huv
    refine (hl u v huv).trans ?_
    exact Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ =>
      ite_capacity_le (hlc h k) fun hhk => ⟨hmenu h u hhk.1, hmenu k v hhk.2⟩
  · intro S
    calc
      (∑ v ∈ S, vd v) ≤ ∑ v ∈ S, vertexLoad vc a v := Finset.sum_le_sum fun v _ => hv v
      _ = ∑ h, ∑ v ∈ S, if a h = some v then vc h else 0 := Finset.sum_comm
      _ ≤ groupUpper vc menu S := by
        unfold groupUpper
        refine Finset.sum_le_sum fun h _ => ?_
        rw [sum_option_indicator]
        cases hh : a h with
        | none =>
          change 0 ≤ if (S ∩ menu h).Nonempty then vc h else 0
          split_ifs <;> simp [hvc h]
        | some v =>
          exact ite_capacity_le (hvc h) fun hvS =>
            ⟨v, Finset.mem_inter.mpr ⟨hvS, hmenu h v hh⟩⟩

private theorem vertexLoad_natCast {H V : Type*} [Fintype H] [DecidableEq V]
    (w : H → ℕ) (a : H → Option V) (v : V) :
    vertexLoad (fun h => (w h : ℝ)) a v = (binLoad w a v : ℝ) := by
  simp only [vertexLoad, binLoad, Nat.cast_sum, binItems, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs <;> simp

private theorem sum_binLoad {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V]
    (w : H → ℕ) (a : H → Option V) :
    (∑ v, binLoad w a v) = ∑ h, if a h = none then 0 else w h := by
  simp only [binLoad, binItems, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [sum_option_indicator]
  cases a h <;> simp

private theorem card_eq_three_of_sum {H : Type*} (s : Finset H) (w : H → ℕ) (B : ℕ)
    (hB : 0 < B) (hs : ∑ h ∈ s, w h = B)
    (hw : ∀ h ∈ s, B < 4 * w h ∧ 2 * w h < B) : s.card = 3 := by
  have hne : s.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hs
    omega
  have hlo : (∑ h ∈ s, 2 * w h) < ∑ _h ∈ s, B :=
    Finset.sum_lt_sum_of_nonempty hne fun h hh => (hw h hh).2
  have hhi : (∑ _h ∈ s, B) < ∑ h ∈ s, 4 * w h :=
    Finset.sum_lt_sum_of_nonempty hne fun h hh => (hw h hh).1
  rw [← Finset.mul_sum, hs] at hlo hhi
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hlo hhi
  have hcard_lo : 2 < s.card := Nat.lt_of_mul_lt_mul_right hlo
  have hcard_hi : s.card < 4 := Nat.lt_of_mul_lt_mul_right hhi
  omega

private theorem feasible_iff_three_partition {H V : Type*} [Fintype H] [Fintype V]
    [DecidableEq V] (w : H → ℕ) (B : ℕ) (hB : 0 < B)
    (htotal : (∑ h, w h) = Fintype.card V * B)
    (hw : ∀ h, B < 4 * w h ∧ 2 * w h < B) :
    (∃ a : H → Option V,
      feasible (fun h => (w h : ℝ)) (fun _ _ => 0) (fun _ => (B : ℝ)) (fun _ _ => 0) ∅ a) ↔
    ∃ a : H → V, ∀ v, (binItems (some ∘ a) v).card = 3 ∧ binLoad w (some ∘ a) v = B := by
  constructor
  · rintro ⟨a, hv, _⟩
    have hbin (v : V) : B ≤ binLoad w a v := by
      have h := hv v
      rw [vertexLoad_natCast] at h
      change (B : ℝ) ≤ (binLoad w a v : ℝ) at h
      exact_mod_cast h
    let used (h : H) := if a h = none then 0 else w h
    have hused (h : H) : used h ≤ w h := by
      dsimp [used]
      split_ifs <;> simp
    have htotal' : (∑ v : V, B) = ∑ h, w h := by
      simpa [nsmul_eq_mul] using htotal.symm
    have hsum : (∑ v, binLoad w a v) = ∑ h, used h := sum_binLoad w a
    have hbin_sum : (∑ v, binLoad w a v) = ∑ v : V, B := by
      apply le_antisymm _ (Finset.sum_le_sum fun v _ => hbin v)
      calc
        (∑ v, binLoad w a v) = ∑ h, used h := hsum
        _ ≤ ∑ h, w h := Finset.sum_le_sum fun h _ => hused h
        _ = ∑ v : V, B := htotal'.symm
    have hused_sum : (∑ h, used h) = ∑ h, w h := hsum.symm.trans (hbin_sum.trans htotal')
    have hbin_eq (v : V) : binLoad w a v = B :=
      ((Finset.sum_eq_sum_iff_of_le (fun v _ => hbin v)).mp hbin_sum.symm v
        (Finset.mem_univ v)).symm
    have hall (h : H) : ∃ v, a h = some v := by
      cases hh : a h with
      | none =>
        have heq := (Finset.sum_eq_sum_iff_of_le (fun h _ => hused h)).mp hused_sum h
          (Finset.mem_univ h)
        have hzero : 0 = w h := by simpa [used, hh] using heq
        have hpos := (hw h).1
        omega
      | some v => exact ⟨v, rfl⟩
    choose b hb using hall
    have hab : some ∘ b = a := funext fun h => (hb h).symm
    refine ⟨b, fun v => ?_⟩
    rw [hab]
    exact ⟨card_eq_three_of_sum (binItems a v) w B hB (hbin_eq v) (fun h _ => hw h), hbin_eq v⟩
  · rintro ⟨a, ha⟩
    refine ⟨some ∘ a, ?_, ?_⟩
    · intro v
      rw [vertexLoad_natCast, (ha v).2]
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_337619.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact @feasible_iff_linearFeasible
  · exact @strictFeasible_iff_linearFeasible
  · exact @branch_bounds
  · exact @feasible_iff_three_partition
