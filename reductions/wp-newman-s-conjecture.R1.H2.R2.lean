import OMAReductions.R_wp_newman_s_conjecture_R1
-- Credit: @billylubanski
namespace OMA.R_wp_newman_s_conjecture_R1_H2_R2
open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/Erdos325.erdos_325.variants.weaker.R3.lean#L177-L201 (via LTS Wiki)
lemma card_sq_le_card_image_mul {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    S.card ^ 2 ≤ (S.image f).card * ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card := by
  have h1 : S.card = ∑ n ∈ S.image f, (S.filter (fun a => f a = n)).card :=
    card_eq_sum_card_fiberwise (fun a ha => mem_coe.2 (mem_image_of_mem f (mem_coe.1 ha)))
  have h2 : ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card
      = ∑ n ∈ S.image f, (S.filter (fun a => f a = n)).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := S.image f)]
    · refine sum_congr rfl fun n _ => ?_
      rw [sq, ← card_product]
      congr 1
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hn⟩
        exact ⟨⟨ha, hn⟩, hb, hab.symm.trans hn⟩
      · rintro ⟨⟨ha, hna⟩, hb, hnb⟩
        exact ⟨⟨⟨ha, hb⟩, hna.trans hnb.symm⟩, hna⟩
    · intro p hp
      have hp' := (mem_filter.1 (mem_coe.1 hp)).1
      exact mem_coe.2 (mem_image_of_mem f (mem_product.1 hp').1)
  rw [h2]
  calc S.card ^ 2 = (∑ n ∈ S.image f, (S.filter (fun a => f a = n)).card) ^ 2 := by rw [← h1]
    _ ≤ (S.image f).card * ∑ n ∈ S.image f, (S.filter (fun a => f a = n)).card ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := S.image f)
          (f := fun n => (S.filter (fun a => f a = n)).card)

/-- A collision estimate on samples at cofinal odd moduli. No residue is specified. -/
def H1 : Prop := ∀ K : ℕ, 2 ≤ K → ∃ L : ℕ, Odd L ∧
    (∀ d : ℕ, d ≤ K → Odd d → d ∣ L) ∧
    ∃ S : Finset ℕ, (K-1)*L*((S ×ˢ S).filter (fun z =>
      Fintype.card (Nat.Partition z.1) % L = Fintype.card (Nat.Partition z.2) % L)).card <
      K*S.card^2

/-- Every occupied class splits when a single binary digit is added. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∀ i : ℕ, ∃ j : ℕ,
    Fintype.card (Nat.Partition j) % m = Fintype.card (Nat.Partition i) % m ∧
    Fintype.card (Nat.Partition j) % (2*m) ≠ Fintype.card (Nat.Partition i) % (2*m)

/-- Missing one class at d deletes a whole fiber of size L/d at L. -/
theorem collision_obstruction (f : ℕ → ℕ) (S : Finset ℕ) {d k r : ℕ} (hr : r < d)
    (miss : ∀ n, f n % d ≠ r) (hk : 0 < k) :
    d*S.card^2 ≤ (d-1)*(d*k)*((S ×ˢ S).filter
      (fun z => f z.1 % (d*k) = f z.2 % (d*k))).card := by
  let g := fun i => f i % (d*k)
  let h := fun i => r+i*d
  have hd : 0 < d := by omega
  have inj : Function.Injective h := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have dis : Disjoint (S.image g) ((range k).image h) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,eq⟩ := mem_image.mp hw
    apply miss i
    change r+j*d=f i % (d*k) at eq
    rw [← Nat.mod_mul_right_mod (f i) d k, ← eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have sub : S.image g ∪ (range k).image h ⊆ range (d*k) := by
    intro x hx
    rw [mem_range]
    rcases mem_union.mp hx with l|l
    · obtain ⟨i,_,rfl⟩ := mem_image.mp l
      exact Nat.mod_lt _ (Nat.mul_pos hd hk)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp l
      have bound := Nat.mul_le_mul_right d (show j+1 ≤ k from mem_range.mp hj)
      dsimp [h]
      nlinarith only [hr,bound]
  have num := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_range,card_range] at num
  have size : d*(S.image g).card ≤ (d-1)*(d*k) := by
    have le := Nat.mul_le_mul_left d num
    rw [Nat.sub_mul,one_mul]
    nlinarith only [le, Nat.sub_add_cancel (show d*k ≤ d*(d*k) by
      exact Nat.le_mul_of_pos_left _ hd)]
  have cs := card_sq_le_card_image_mul S g
  exact (Nat.mul_le_mul_left d cs).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ size)

theorem odd_hit (a : H1) (d : ℕ) (odd : Odd d) (r : ℕ) (hr : r < d) :
    ∃ n, Fintype.card (Nat.Partition n) % d = r := by
  by_cases one : d=1
  · subst d
    exact ⟨0,by rw [Nat.mod_one]; omega⟩
  obtain ⟨L,hL,div,S,small⟩ := a d (by omega)
  obtain ⟨k,rfl⟩ := div d le_rfl odd
  have hk : 0 < k := (Nat.odd_mul.mp hL).2.pos
  by_contra! miss
  exact small.not_ge (collision_obstruction (fun n => Fintype.card (Nat.Partition n)) S hr miss hk)

private theorem two_choices {x m : ℕ} (hx : x < 2*m) :
    x = x%m ∨ x = x%m+m := by
  by_cases h : x < m
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · right
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ x),Nat.mod_eq_of_lt (show x - m < m by omega)]
    omega

theorem all_hit (a : H1) (b : H2) (m : ℕ) (hm : 0 < m) (r : ℕ) (hr : r < m) :
    ∃ n, Fintype.card (Nat.Partition n) % m = r := by
  induction m using Nat.strong_induction_on generalizing r with
  | h m ih =>
    rcases Nat.even_or_odd m with ev|odd
    · obtain ⟨d,hd⟩ := ev
      rw [← two_mul] at hd
      subst m
      have pos : 0 < d := by omega
      obtain ⟨i,hi⟩ := ih d (by omega) pos (r%d) (Nat.mod_lt _ pos)
      obtain ⟨j,hj,ne⟩ := b d pos i
      have ht : 0 < 2*d := by omega
      have left := two_choices (Nat.mod_lt (Fintype.card (Nat.Partition i)) ht)
      have right := two_choices (Nat.mod_lt (Fintype.card (Nat.Partition j)) ht)
      rw [Nat.mod_mul_left_mod,hi] at left
      rw [Nat.mod_mul_left_mod,hj,hi] at right
      have target := two_choices hr
      by_cases e : Fintype.card (Nat.Partition i) % (2*d) = r
      · exact ⟨i,e⟩
      · exact ⟨j,by omega⟩
    · exact odd_hit a m odd r hr

theorem main : H1 → H2 → OMA.R_wp_newman_s_conjecture_R1.H2 := by
  intro a b m hm _ r hr
  exact all_hit a b m (by omega) r hr

end OMA.R_wp_newman_s_conjecture_R1_H2_R2
