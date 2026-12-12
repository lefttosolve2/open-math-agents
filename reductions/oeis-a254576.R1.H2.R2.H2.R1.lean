import OMAReductions.R_oeis_a254576_R1_H2_R2

-- Reduction oeis-a254576.R1.H2.R2.H2.R1 of step oeis-a254576.R1.H2.R2.H2
-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a254576_R1_H2_R2_H2_R1

/- The even-m branch permits gaps of two. The square of the tail
Euler ratio then telescopes. In the head, including 3 or 5 excludes
all prime factors congruent to one modulo that prime. In all four
cases the head ratio is at most three. This adapts the fourth-power
argument of PR 269276 to a different family of supports. -/

lemma single (b q : ℕ) (h : b+3 ≤ q) :
    b * q^2 ≤ (b+2) * (q-1)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show b+3+k-1 = b+2+k by omega]
  calc
    _ ≤ b * (b+3+k)^2 + (3*b + 2*b*k + 2*k^2 + 8*k + 8) := Nat.le_add_right _ _
    _ = _ := by ring

lemma spaced (s : Finset ℕ) (b : ℕ)
    (hs : ∀ q ∈ s, b+3 ≤ q ∧ q % 2 = 1) :
    b * (∏ q ∈ s, q)^2 ≤ (b + 2*s.card) * (∏ q ∈ s, (q-1))^2 := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert q s lt ih =>
    have nq : q ∉ s := fun h => (lt_self_iff_false q).mp (lt q h)
    obtain ⟨lo, res⟩ := hs q (Finset.mem_insert_self _ _)
    have tail := ih (b+2) (by
      intro r hr
      have h := lt r hr
      have hr' := hs r (Finset.mem_insert_of_mem hr)
      exact ⟨by omega, hr'.2⟩)
    rw [Finset.prod_insert nq, Finset.prod_insert nq, Finset.card_insert_of_notMem nq,
        mul_pow, mul_pow, ← mul_assoc]
    calc
      _ ≤ ((b+2)*(q-1)^2) * (∏ r ∈ s, r)^2 :=
        Nat.mul_le_mul_right _ (single b q lo)
      _ = (q-1)^2 * ((b+2) * (∏ r ∈ s, r)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ tail
      _ = _ := by ring

lemma subset_bound (s t : Finset ℕ) (sub : s ⊆ t)
    (bound : 16 * (∏ q ∈ t, q) ≤ 48 * ∏ q ∈ t, (q-1))
    (pos : ∀ q ∈ t, 0 < q) :
    16 * (∏ q ∈ s, q) ≤ 48 * ∏ q ∈ s, (q-1) := by
  have hp : 0 < ∏ q ∈ t \ s, q :=
    Finset.prod_pos fun q h => pos q (Finset.mem_sdiff.mp h).1
  have le : (∏ q ∈ t \ s, (q-1)) ≤ ∏ q ∈ t \ s, q :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ 16, mul_left_comm _ 48, Finset.prod_sdiff sub]
  exact bound.trans (Nat.mul_le_mul_left 48 (by
    rw [← Finset.prod_sdiff (f := fun q => q-1) sub]
    exact Nat.mul_le_mul_right _ le))

lemma cutoff (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ Odd q)
    (h3 : 3 ∈ s → ∀ q ∈ s, q % 3 ≠ 1)
    (h5 : 5 ∈ s → ∀ q ∈ s, q % 5 ≠ 1) :
    let u := s.filter (fun q => q < 512)
    16 * (∏ q ∈ u, q) ≤ 48 * ∏ q ∈ u, (q-1) := by
  by_cases a : 3 ∈ s <;> by_cases b : 5 ∈ s
  · let T := (Finset.range 512).filter (fun q => q % 2 = 1 ∧ q % 3 ≠ 1 ∧ q % 5 ≠ 1 ∧ Nat.Prime q)
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        h3 a q mem, h5 b q mem, (hp q mem).1⟩
    · decide +kernel
    · exact fun q hq => (Finset.mem_filter.mp hq).2.2.2.2.pos
  · let T := (Finset.range 512).filter (fun q => q % 2 = 1 ∧ q % 3 ≠ 1 ∧ q ≠ 5 ∧ Nat.Prime q)
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        h3 a q mem, (by rintro rfl; exact b mem), (hp q mem).1⟩
    · decide +kernel
    · exact fun q hq => (Finset.mem_filter.mp hq).2.2.2.2.pos
  · let T := (Finset.range 512).filter (fun q => q % 2 = 1 ∧ q ≠ 3 ∧ q % 5 ≠ 1 ∧ Nat.Prime q)
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        (by rintro rfl; exact a mem), h5 b q mem, (hp q mem).1⟩
    · decide +kernel
    · exact fun q hq => (Finset.mem_filter.mp hq).2.2.2.2.pos
  · let T := (Finset.range 512).filter (fun q => q % 2 = 1 ∧ q ≠ 3 ∧ q ≠ 5 ∧ Nat.Prime q)
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        (by rintro rfl; exact a mem), (by rintro rfl; exact b mem), (hp q mem).1⟩
    · decide +kernel
    · exact fun q hq => (Finset.mem_filter.mp hq).2.2.2.2.pos

lemma estimate (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ Odd q)
    (h3 : 3 ∈ s → ∀ q ∈ s, q % 3 ≠ 1) (h5 : 5 ∈ s → ∀ q ∈ s, q % 5 ≠ 1)
    (few : (s.filter (fun q => 512 ≤ q)).card ≤ 182) :
    16 * (∏ q ∈ s, q) < 63 * ∏ q ∈ s, (q-1) := by
  let u := s.filter (fun q => q < 512)
  let v := s \ u
  have sub : u ⊆ s := Finset.filter_subset _ _
  have sm : 16 * (∏ q ∈ u, q) ≤ 48 * ∏ q ∈ u, (q-1) := cutoff s hp h3 h5
  have lg := spaced v 510 (by
    intro q hq
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hq
    have lo : ¬ q < 512 := fun h => out (Finset.mem_filter.mpr ⟨mem,h⟩)
    have res := Nat.odd_iff.mp (hp q mem).2
    exact ⟨by omega,res⟩)
  have size : v.card ≤ 182 := by
    apply le_trans (Finset.card_le_card _) few
    intro q hq
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_filter.mpr ⟨mem, le_of_not_gt (fun h => out (Finset.mem_filter.mpr ⟨mem,h⟩))⟩
  have big : 510 * (∏ q ∈ v, q)^2 ≤ 874 * (∏ q ∈ v, (q-1))^2 :=
    lg.trans (Nat.mul_le_mul_right _ (by omega))
  let D := ∏ q ∈ s, (q-1)
  have pos : 0 < D := Finset.prod_pos fun q h => by have := (hp q h).1.two_le; omega
  have splitP : (∏ q ∈ s, q) = (∏ q ∈ v, q) * ∏ q ∈ u, q := (Finset.prod_sdiff sub).symm
  have splitD : D = (∏ q ∈ v, (q-1)) * ∏ q ∈ u, (q-1) := (Finset.prod_sdiff sub).symm
  change _ < 63 * D
  apply lt_of_not_ge
  intro rev
  have hlt : 510 * (16 * (∏ q ∈ s, q))^2 < 510 * (63 * D)^2 := by
    calc
      _ = (510 * (∏ q ∈ v, q)^2) * (16 * ∏ q ∈ u, q)^2 := by rw [splitP]; ring
      _ ≤ _ := Nat.mul_le_mul big (Nat.pow_le_pow_left sm 2)
      _ = (874*48^2)*D^2 := by rw [splitD]; ring
      _ < (510*63^2) * D^2 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = _ := by ring
  exact (not_le_of_gt hlt) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rev 2))

def H1 : Prop :=
  ∀ (s : Finset ℕ) (m : ℕ), 182 < (s.filter (fun q => 512 ≤ q)).card →
    3 ∈ s → (∀ q ∈ s, q % 3 ≠ 1) → (5 ∈ s → ∀ q ∈ s, q % 5 ≠ 1) →
    (∀ q ∈ s, q.Prime ∧ Odd q) →
    (∏ q ∈ s, q) + 1 = 2 ^ s.card * m →
    Nat.Prime ((∏ q ∈ s, q) + 2) → Even m →
    let d := ∏ q ∈ s, (q - 1) / 2
    Nat.Coprime (∏ q ∈ s, q) d → d ∣ m → m < 4 * d

def H2 : Prop :=
  ∀ (s : Finset ℕ) (m : ℕ), 182 < (s.filter (fun q => 512 ≤ q)).card →
    3 ∉ s → (5 ∈ s → ∀ q ∈ s, q % 5 ≠ 1) →
    (∀ q ∈ s, q.Prime ∧ Odd q) →
    (∏ q ∈ s, q) + 1 = 2 ^ s.card * m →
    Nat.Prime ((∏ q ∈ s, q) + 2) → Even m →
    let d := ∏ q ∈ s, (q - 1) / 2
    Nat.Coprime (∏ q ∈ s, q) d → d ∣ m → m < 4 * d

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H2_R2.H2 := by
  intro h1 h2 s m size hp eq prime evenM
  let d := ∏ q ∈ s, (q-1)/2
  change Nat.Coprime (∏ q ∈ s, q) d → d ∣ m → m < 4*d
  intro cop hd
  have h3x : 3 ∈ s → ∀ q ∈ s, q % 3 ≠ 1 := by
    intro mem q hq h
    have a : 3 ∣ ∏ q ∈ s, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) mem
    have res := Nat.odd_iff.mp (hp q hq).2
    have b : 3 ∣ d := dvd_trans (show 3 ∣ (q-1)/2 by omega)
      (Finset.dvd_prod_of_mem (fun q : ℕ => (q-1)/2) hq)
    have c := dvd_mul_of_dvd_right (dvd_trans b hd) (2^s.card)
    omega
  have h5x : 5 ∈ s → ∀ q ∈ s, q % 5 ≠ 1 := by
    intro mem q hq h
    have a : 5 ∣ ∏ q ∈ s, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) mem
    have res := Nat.odd_iff.mp (hp q hq).2
    have b : 5 ∣ d := dvd_trans (show 5 ∣ (q-1)/2 by omega)
      (Finset.dvd_prod_of_mem (fun q : ℕ => (q-1)/2) hq)
    have c := dvd_mul_of_dvd_right (dvd_trans b hd) (2^s.card)
    omega
  by_cases few : (s.filter (fun q => 512 ≤ q)).card ≤ 182
  · have h := estimate s hp h3x h5x few
    have prod : (∏ q ∈ s, (q-1)) = 2^s.card * d := by
      calc
        _ = ∏ q ∈ s, 2 * ((q-1)/2) := by
          refine Finset.prod_congr rfl ?_
          intro q hq
          have := Nat.odd_iff.mp (hp q hq).2
          omega
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    have pow : 16 ≤ 2^s.card := Nat.pow_le_pow_right (by decide : 0 < 2) size
    have hm : 0 < m := by
      by_contra! hz
      have e : m = 0 := by omega
      rw [e, mul_zero] at eq
      omega
    have pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
    have lo : 16 ≤ 2^s.card*d := by simpa using Nat.mul_le_mul pow pos
    rw [prod] at h
    change m < 4*d
    apply Nat.lt_of_mul_lt_mul_left (a := 2^s.card)
    rw [← eq, mul_left_comm (2^s.card) 4]
    omega
  · by_cases mem : 3 ∈ s
    · exact h1 s m (by omega) mem (h3x mem) h5x hp eq prime evenM cop hd
    · exact h2 s m (by omega) mem h5x hp eq prime evenM cop hd

end OMA.R_oeis_a254576_R1_H2_R2_H2_R1
