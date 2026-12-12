import OMAStatements.S_oeis_a399147

-- Credit: @Deldor14
-- The odd-angle grid and local two-crossings count occur in @ordinarybob's
-- project notes. This reduction formalizes the grid arithmetic and gluing.

namespace OMA.R_oeis_a399147_R1
open OMA.S_oeis_a399147

/-- Three distinct orders cannot meet in relative interiors of sides. -/
def H1 : Prop :=
  let sides (r : ℕ) := {p : ℝ × ℝ | ∃ i : Fin r,
    p ∈ openSegment ℝ (vertex r i.val) (vertex r (i.val + 1))}
  ∀ m k l : ℕ, 3 ≤ m → m < k → k < l → Disjoint (sides m ∩ sides k) (sides l)

/-- For one pair, two proper crossings per unmatched vertex of the smaller polygon. -/
def H2 : Prop :=
  let sides (r : ℕ) := {p : ℝ × ℝ | ∃ i : Fin r,
    p ∈ openSegment ℝ (vertex r i.val) (vertex r (i.val + 1))}
  ∀ m k : ℕ, 3 ≤ m → m < k →
    (sides m ∩ sides k).encard = ((2 * (m - ((Finset.range m).filter fun i =>
      ∃ j : Fin k, vertex m i = vertex k j.val).card) : ℕ) : ℕ∞)

lemma grid_parameter {a b g i j : ℕ} (hg : 0 < g) (ha : 0 < a)
    (cop : a.Coprime b) (he : (2*i+1)*(b*g) = (2*j+1)*(a*g)) :
    ∃ t, Odd a ∧ Odd b ∧ Odd t ∧ 2*i+1 = a*t ∧ 2*j+1 = b*t := by
  have eqn : (2*i+1)*b = (2*j+1)*a := Nat.mul_right_cancel hg (by simpa [Nat.mul_assoc] using he)
  have dv : a ∣ (2*i+1)*b := ⟨2*j+1, by simpa [Nat.mul_comm] using eqn⟩
  obtain ⟨t, ht⟩ := cop.dvd_of_dvd_mul_right dv
  have hu : 2*j+1 = b*t := Nat.eq_of_mul_eq_mul_left ha (by
    calc a*(2*j+1) = ((2*i+1)*b) := by simpa [Nat.mul_comm] using eqn.symm
         _ = a*(b*t) := by rw [ht]; ring)
  have oa : Odd (a*t) := ht ▸ (show Odd (2*i+1) from ⟨i,rfl⟩)
  have ob : Odd (b*t) := hu ▸ (show Odd (2*j+1) from ⟨j,rfl⟩)
  exact ⟨t, (Nat.odd_mul.mp oa).1, (Nat.odd_mul.mp ob).1, (Nat.odd_mul.mp oa).2, ht, hu⟩

lemma grid_card {a b g : ℕ} (ha : 0 < a) (hg : 0 < g) (cop : a.Coprime b) :
    (((Finset.range (a*g)).filter fun i => ∃ j : Fin (b*g), (2*i+1)*(b*g) = (2*j.val+1)*(a*g))).card = if Odd a ∧ Odd b then g else 0 := by
  classical
  by_cases odd : Odd a ∧ Odd b
  · rw [if_pos odd]
    obtain ⟨⟨u, au⟩, ⟨v, bv⟩⟩ := odd
    have himage : ((Finset.range (a*g)).filter fun i => ∃ j : Fin (b*g), (2*i+1)*(b*g) = (2*j.val+1)*(a*g)) = (Finset.range g).image (fun q => a*q+u) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hi,j,hj⟩
        obtain ⟨t, _, _, ⟨q,hq⟩, ht, _⟩ := grid_parameter hg ha cop hj
        have hidx : a*q+u = i := by rw [hq] at ht; nlinarith only [ht,au]
        refine ⟨q, ?_, hidx⟩
        by_contra! h
        have := Nat.mul_le_mul_left a h
        omega
      · rintro ⟨q,hq,rfl⟩
        have hm := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hq)
        have hk := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hq)
        simp only [Nat.mul_succ] at hm hk
        refine ⟨by omega, ⟨b*q+v, by omega⟩, ?_⟩
        change (2*(a*q+u)+1)*(b*g) = (2*(b*q+v)+1)*(a*g)
        rw [au,bv]
        ring
    rw [himage, Finset.card_image_of_injective, Finset.card_range]
    intro x y he
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel he)
  · rw [if_neg odd, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, oa, ob, _⟩ := grid_parameter hg ha cop hj
    exact odd ⟨oa,ob⟩

/-- The arithmetic correction to the pair count is exactly the gcd when the
two orders have equal 2-adic valuation, and zero otherwise. -/
lemma shared_card (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (((Finset.range m).filter fun i => ∃ j : Fin k, (2*i+1)*k = (2*j.val+1)*m)).card = if m.factorization 2 = k.factorization 2 then m.gcd k else 0 := by
  let g := m.gcd k
  let a := m/g
  let b := k/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k hm
  have ma : a*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m k)
  have kb : b*g = k := Nat.div_mul_cancel (Nat.gcd_dvd_right m k)
  have ha : 0 < a := Nat.pos_of_ne_zero (fun he => by
    rw [he, Nat.zero_mul] at ma
    exact hm.ne' ma.symm)
  have hb : 0 < b := Nat.pos_of_ne_zero (fun he => by
    rw [he, Nat.zero_mul] at kb
    exact hk.ne' kb.symm)
  have cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hval : m.factorization 2 = k.factorization 2 ↔ a.factorization 2 = b.factorization 2 := by
    rw [← ma, ← kb, Nat.factorization_mul ha.ne' hg.ne', Nat.factorization_mul hb.ne' hg.ne']
    simp
  have nodiv : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨h,h'⟩
    have := Nat.dvd_gcd h h'
    rw [cop.gcd_eq_one] at this
    norm_num at this
  have oddval : (Odd a ∧ Odd b) ↔ m.factorization 2 = k.factorization 2 := by
    rw [hval, ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, even_iff_two_dvd, even_iff_two_dvd]
    by_cases da : 2 ∣ a <;> by_cases db : 2 ∣ b
    · exact (nodiv ⟨da, db⟩).elim
    · simp [da, db, Nat.factorization_eq_zero_of_not_dvd db,
        (Nat.prime_two.factorization_pos_of_dvd ha.ne' da).ne']
    · simp [da, db, Nat.factorization_eq_zero_of_not_dvd da,
        (Nat.prime_two.factorization_pos_of_dvd hb.ne' db).ne]
    · simp [da, db, Nat.factorization_eq_zero_of_not_dvd da, Nat.factorization_eq_zero_of_not_dvd db]
  calc (((Finset.range m).filter fun i => ∃ j : Fin k, (2*i+1)*k = (2*j.val+1)*m)).card = (((Finset.range (a*g)).filter fun i => ∃ j : Fin (b*g), (2*i+1)*(b*g) = (2*j.val+1)*(a*g))).card := by rw [ma,kb]
       _ = _ := by simp only [grid_card ha hg cop, oddval]; rfl

/-- All indices represent angles in the same half-open period. Thus equality of
the actual Cartesian vertices is equivalent to equality on the odd-angle grid. -/
lemma vertex_eq_grid {m k : ℕ} (i : Fin m) (j : Fin k) :
    vertex m i.val = vertex k j.val ↔ (2*i.val+1)*k = (2*j.val+1)*m := by
  let ang (r t : ℕ) := (2*(t : ℝ)+1)*Real.pi / r
  have bound {r : ℕ} (t : Fin r) : ang r t.val ∈ Set.Ico 0 (0+2*Real.pi) := by
    have hr : 0 < (r : ℝ) := by exact_mod_cast t.pos
    have ht : (2*(t.val : ℝ)+1) < 2*(r : ℝ) := by
      exact_mod_cast (show 2*t.val+1 < 2*r by omega)
    refine ⟨by dsimp [ang]; positivity, ?_⟩
    rw [zero_add]
    apply (div_lt_iff₀ hr).mpr
    calc (2*(t.val : ℝ)+1)*Real.pi < (2*(r : ℝ))*Real.pi :=
           mul_lt_mul_of_pos_right ht Real.pi_pos
         _ = _ := by ring
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
  have linear : ang m i.val = ang k j.val ↔ (2*i.val+1)*k = (2*j.val+1)*m := by
    dsimp [ang]
    rw [div_eq_div_iff hm hk]
    calc _ ↔ ((2*(i.val : ℝ)+1)*k)*Real.pi = ((2*(j.val : ℝ)+1)*m)*Real.pi := by ring_nf
         _ ↔ _ := by rw [mul_left_inj' Real.pi_ne_zero]; norm_cast
  constructor
  · intro h
    apply linear.mp
    letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
    have hangle := Real.Angle.cos_sin_inj (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (bound i) (bound j)).mp hangle
  · intro h
    change (Real.cos (ang m i.val),Real.sin (ang m i.val)) =
      (Real.cos (ang k j.val),Real.sin (ang k j.val))
    rw [linear.mpr h]

lemma shared_vertices (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ((Finset.range m).filter fun i => ∃ j : Fin k, vertex m i = vertex k j.val).card =
      if m.factorization 2 = k.factorization 2 then m.gcd k else 0 := by
  rw [← shared_card m k hm hk]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact exists_congr (fun j => vertex_eq_grid (⟨i, Finset.mem_range.mp hi⟩ : Fin m) j)

lemma two_orders {s : Set ℕ} :
    2 ≤ s.encard ↔ ∃ m k, m ∈ s ∧ k ∈ s ∧ m < k := by
  rw [show (2 : ℕ∞) = 1+1 by rfl, ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤),
    Set.one_lt_encard_iff]
  constructor
  · rintro ⟨a,b,ha,hb,hab⟩
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨_,_,ha,hb,h⟩
    · exact ⟨_,_,hb,ha,h⟩
  · rintro ⟨a,b,ha,hb,hab⟩
    exact ⟨a,b,ha,hb,hab.ne⟩

lemma only_two (triples : H1) {n m k : ℕ} {p : ℝ × ℝ}
    (hm : m ∈ incidentOrders n p) (hk : k ∈ incidentOrders n p) (hlt : m < k) :
    incidentOrders n p ⊆ {m,k} := by
  intro l hl
  change l = m ∨ l = k
  by_contra! h
  have no {x y z : ℕ} (hx : x ∈ incidentOrders n p) (hy : y ∈ incidentOrders n p)
      (hz : z ∈ incidentOrders n p) (xy : x < y) (yz : y < z) : False :=
    Set.disjoint_left.mp (triples x y z hx.1 xy yz) ⟨hx.2.2,hy.2.2⟩ hz.2.2
  rcases lt_or_gt_of_ne h.1 with h₁ | h₁
  · exact no hl hm hk h₁ hlt
  rcases lt_or_gt_of_ne h.2 with h₂ | h₂
  · exact no hm hl hk h₁ h₂
  · exact no hm hk hl hlt h₂

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399147.main := by
  classical
  intro triples pairs n hn
  constructor
  · intro p
    by_cases h : 2 ≤ (incidentOrders n p).encard
    · obtain ⟨m,k,hm,hk,hlt⟩ := two_orders.mp h
      exact (Set.encard_le_encard (only_two triples hm hk hlt)).trans_eq (Set.encard_pair hlt.ne)
    · exact le_of_lt (lt_of_not_ge h)
  let indices := (Finset.Icc 3 n).sigma (fun k => Finset.Ico 3 k)
  let sides (r : ℕ) := {p : ℝ × ℝ | ∃ i : Fin r,
    p ∈ openSegment ℝ (vertex r i.val) (vertex r (i.val + 1))}
  let F (t : Σ _ : ℕ, ℕ) := sides t.2 ∩ sides t.1
  have data {t : Σ _ : ℕ, ℕ} (ht : t ∈ indices) :
      3 ≤ t.2 ∧ t.2 < t.1 ∧ t.1 ≤ n := by
    obtain ⟨hk,hm⟩ := Finset.mem_sigma.mp ht
    exact ⟨(Finset.mem_Ico.mp hm).1,(Finset.mem_Ico.mp hm).2,(Finset.mem_Icc.mp hk).2⟩
  have incident {t : Σ _ : ℕ, ℕ} {p : ℝ × ℝ} (ht : t ∈ indices) (hp : p ∈ F t) :
      t.2 ∈ incidentOrders n p ∧ t.1 ∈ incidentOrders n p := by
    obtain ⟨h1,h2,h3⟩ := data ht
    exact ⟨⟨h1, by omega,hp.1⟩, ⟨by omega,h3,hp.2⟩⟩
  have cover : crossingPoints n = ⋃ t ∈ (indices : Set (Σ _ : ℕ, ℕ)), F t := by
    ext p
    simp only [crossingPoints, Set.mem_ofPred_eq, two_orders, Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨m,k,hm,hk,hlt⟩
      exact ⟨⟨k,m⟩,Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1,hk.2.1⟩,
        Finset.mem_Ico.mpr ⟨hm.1,hlt⟩⟩,hm.2.2,hk.2.2⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨_,_,(incident ht hp).1,(incident ht hp).2,(data ht).2.1⟩
  have dis : (indices : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint F := by
    intro t ht s hs ne
    apply Set.disjoint_left.mpr
    intro p hpt hps
    obtain ⟨htm,htk⟩ := incident ht hpt
    obtain ⟨hsm,hsk⟩ := incident hs hps
    have sub := only_two triples htm htk (data ht).2.1
    have ha : s.2 = t.2 ∨ s.2 = t.1 := sub hsm
    have hb : s.1 = t.2 ∨ s.1 = t.1 := sub hsk
    have hc := (data hs).2.1
    have hd := (data ht).2.1
    apply ne
    cases t with | mk k m =>
      cases s with | mk l j =>
        simp only at ha hb hc hd
        obtain rfl : k = l := by omega
        obtain rfl : m = j := by omega
        rfl
  rw [cover, indices.finite_toSet.encard_biUnion dis, finsum_mem_coe_finset,
    Finset.sum_sigma]
  unfold conjecturedCount
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨h3, hlt⟩ := Finset.mem_Ico.mp hm
  change (sides m ∩ sides k).encard = _
  rw [pairs m k h3 hlt, shared_vertices m k (by omega) (by omega)]
  push_cast
  rfl

end OMA.R_oeis_a399147_R1
