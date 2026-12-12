import OMAReductions.R_oeis_a023189_R1

-- Credit: @sunidhiashtekar. The modulo-30 necessity lemma is adapted
-- from @nixhound's desk note #1009608. KishanBagaria's PR #218721
-- uses prime tuples for shorter windows. Here six sextuples and one
-- decuple force all fourteen width-13 windows, including every hole.
namespace OMA.R_oeis_a023189_R1_H3_R1
open OMA.S_oeis_a023189

def H1 : Prop := ∀ d ∈ ({{0,4,6,10,16,22}, {0,4,6,10,12,22}, {0,4,10,12,16,22}, {0,6,10,12,18,22}, {0,8,12,18,20,24}, {0,10,12,16,18,22}} : Finset (Finset ℕ)), ∀ B : ℕ, ∃ a > B, ∀ i ∈ d, (a+i).Prime

def H2 : Prop := ∀ B : ℕ, ∃ a > B, ∀ i ∈ ({0,12,14,18,20,24,32,38,48,50} : Finset ℕ), (a+i).Prime

theorem tuple_certificate : ∀ s ∈ table 7, ∃ t ∈ ({({0,2,6,12}, {0,4,6,10,16,22}, 4),
    ({0,6,12}, {0,4,6,10,16,22}, 10),
    ({0,4,6,10,12}, {0,4,6,10,12,22}, 0),
    ({0,2,12}, {0,4,6,10,12,22}, 10),
    ({0,4,10,12}, {0,4,10,12,16,22}, 0),
    ({0,6,8,12}, {0,4,10,12,16,22}, 4),
    ({0,2,6,12}, {0,4,10,12,16,22}, 10),
    ({0,6,10,12}, {0,6,10,12,18,22}, 0),
    ({0,4,6,12}, {0,6,10,12,18,22}, 6),
    ({0,2,8,12}, {0,6,10,12,18,22}, 10),
    ({0,8,12}, {0,8,12,18,20,24}, 0),
    ({0,10,12}, {0,10,12,16,18,22}, 0),
    ({0,2,6,8,12}, {0,10,12,16,18,22}, 10),
    ({0,12}, {0,12,14,18,20,24,32,38,48,50}, 0),
    ({0,2,6,8,12}, {0,12,14,18,20,24,32,38,48,50}, 12),
    ({0,4,12}, {0,12,14,18,20,24,32,38,48,50}, 20)} : Finset (Finset ℕ × Finset ℕ × ℕ)),
    t.1 = s ∧ (t.2.1 ∈ ({{0,4,6,10,16,22}, {0,4,6,10,12,22}, {0,4,10,12,16,22}, {0,6,10,12,18,22}, {0,8,12,18,20,24}, {0,10,12,16,18,22}} : Finset (Finset ℕ)) ∨ t.2.1 = ({0,12,14,18,20,24,32,38,48,50} : Finset ℕ)) ∧
    (∀ i ∈ s, t.2.2+i ∈ t.2.1) ∧
    (∀ q ∈ Finset.range 11, q.Prime → (t.2.1.image (· % q)).card < q) ∧
    t.2.1.card ≤ 10 ∧
    ∀ i ∈ Finset.range 13, i ∉ s → ∃ q ∈ ({2,3,5,7,11} : Finset ℕ),
      ∀ r ∈ Finset.range q, (r+(t.2.2+i))%q = 0 ∨ ∃ j ∈ t.2.1, (r+j)%q = 0 := by
  set_option maxRecDepth 25000 in
  set_option maxHeartbeats 6000000 in
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem wheel_table (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 7) :
    ((Finset.range 30).biUnion fun r =>
      (((Finset.range (2*n-1)).filter fun i => (r+i).Coprime 30).powerset).filter
        fun s => 0 ∈ s ∧ 2*n-1-1 ∈ s) = table n := by interval_cases n <;> decide

private theorem actual_mem {n a : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 7) (ha : 30 < a)
    (s : Finset ℕ) (hs : s ⊆ Finset.range (2*n-1)) (hz : 0 ∈ s)
    (he : 2*n-1-1 ∈ s) (hp : ∀ i ∈ s, (a+i).Prime) : s ∈ table n := by
  rw [← wheel_table n hn hn']
  refine Finset.mem_biUnion.mpr ⟨a%30, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hz,he⟩⟩
  intro i hi
  have hc := (hp i hi).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 30) (by omega : 30 < a+i))
  have e : a%30+i ≡ a+i [MOD 30] := (Nat.mod_modEq _ _).add_right _
  exact Finset.mem_filter.mpr ⟨hs hi,e.gcd_eq.trans hc⟩

private theorem necessary {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 7) (s : Finset ℕ)
    (h : recurring (2*n-1) s) : s ∈ table n := by
  obtain ⟨hs,hz,he,hi⟩ := h
  obtain ⟨a,ha,ha'⟩ := Set.infinite_iff_exists_gt.mp hi 30
  exact actual_mem hn hn' ha' s hs hz he fun i h => (ha.2 i (Finset.mem_range.mp (hs h))).mpr h

set_option maxRecDepth 20000 in
private theorem extensions (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 7) :
    ∀ s ∈ table n, ∃ q ∈ table 7, ∃ d ∈ Finset.range 13,
      d+(2*n-1) ≤ 13 ∧ ((Finset.range (2*n-1)).filter fun i => d+i ∈ q) = s := by
  interval_cases n <;> decide

private theorem endpoints (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 7) :
    ∀ s ∈ table n, 0 ∈ s ∧ 2*n-1-1 ∈ s := by interval_cases n <;> decide


private theorem long_flags (h1 : H1) (h2 : H2) (s : Finset ℕ) (hs : s ∈ table 7)
    (B : ℕ) : ∃ a > B, 30 < a ∧ ∀ i < 13, (a+i).Prime ↔ i ∈ s := by
  obtain ⟨t,_,_,hd,hsub,_,_,hkill⟩ := tuple_certificate s hs
  obtain ⟨b,hb,hpr⟩ : ∃ b > max B 30, ∀ j ∈ t.2.1, (b+j).Prime := by
    rcases hd with h | h
    · exact h1 _ h _
    · rw [h]; exact h2 _
  refine ⟨b+t.2.2,by omega,by omega,fun i hi => ⟨?_,fun h => by simpa [Nat.add_assoc] using hpr _ (hsub i h)⟩⟩
  intro hip
  by_contra hnot
  obtain ⟨q,hq,hr⟩ := hkill i (Finset.mem_range.mpr hi) hnot
  have hbounds : 1 < q ∧ q ≤ 11 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    omega
  have indiv (j : ℕ) (hj : (b+j).Prime) : (b%q + j)%q ≠ 0 := by
    intro hx
    have hzero : (b+j)%q = 0 := by simpa only [Nat.mod_add_mod] using hx
    have he := hj.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hzero)
    omega
  rcases hr (b%q) (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) with bad | ⟨j,hj,bad⟩
  · exact indiv _ (by simpa [Nat.add_assoc] using hip) bad
  · exact indiv j (hpr j hj) bad

theorem complete_table : H1 → H2 → type_of% @OMA.S_oeis_a023189.main := by
  intro h1 h2 n hn hn' s
  refine ⟨necessary hn hn' s,fun hs => ?_⟩
  obtain ⟨q,hq,d,_,hd,hwin⟩ := extensions n hn hn' s hs
  obtain ⟨hz,he⟩ := endpoints n hn hn' s hs
  refine ⟨hwin ▸ Finset.filter_subset _ _,hz,he,Set.infinite_iff_exists_gt.mpr ?_⟩
  intro B
  obtain ⟨a,ha,ha',flags⟩ := long_flags h1 h2 q hq B
  refine ⟨a+d,⟨by omega,fun i hi => ?_⟩,by omega⟩
  rw [Nat.add_assoc,flags (d+i) (by omega),← hwin]
  simp [hi]

theorem main : H1 → H2 → OMA.R_oeis_a023189_R1.H3 := by
  intro h1 h2 n hn hu s
  exact complete_table h1 h2 n (by omega) hu s

private theorem missing_residue (d : Finset ℕ) (h : ∀ q : ℕ, q.Prime → (d.image (· % q)).card < q) {q : ℕ} (hq : q.Prime) :
    ∃ r : Fin q, ∀ j ∈ d, j%q ≠ r.val := by
  have hc : (d.image (· % q)).card < (Finset.range q).card := by simpa using h q hq
  obtain ⟨r,hr,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨⟨r,Finset.mem_range.mp hr⟩,fun j hj he => hn (Finset.mem_image.mpr ⟨j,hj,he⟩)⟩

private theorem enlarged_card {d : Finset ℕ} {q i : ℕ} (r : Fin q)
    (hmiss : ∀ j ∈ d, j%q ≠ r.val) (hi : i%q ≠ r.val) :
    ((insert i d).image (· % q)).card < q := by
  have incl : (insert i d).image (· % q) ⊆ (Finset.range q).erase r.val := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_range.mpr (Nat.mod_lt _ (by have := r.isLt; omega))⟩
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact hi
    · exact hmiss j h
  have hc := Finset.card_le_card incl
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr r.isLt),Finset.card_range] at hc
  have := r.isLt
  omega

/-- With at most nine prescribed prime sites, a modular obstruction cannot
force all five even sites inside a prospective gap of twelve to be composite. -/
theorem nine_insufficient (d : Finset ℕ) (ha : ∀ q : ℕ, q.Prime → (d.image (· % q)).card < q) (hn : d.card ≤ 9) (hz : 0 ∈ d) :
    ∃ i ∈ ({2,4,6,8,10} : Finset ℕ), ∀ q : ℕ, q.Prime → ((insert i d).image (· % q)).card < q := by
  obtain ⟨r₂,h₂⟩ := missing_residue d ha (by decide : Nat.Prime 2)
  obtain ⟨r₃,h₃⟩ := missing_residue d ha (by decide : Nat.Prime 3)
  obtain ⟨r₅,h₅⟩ := missing_residue d ha (by decide : Nat.Prime 5)
  obtain ⟨r₇,h₇⟩ := missing_residue d ha (by decide : Nat.Prime 7)
  have hr₂ : r₂.val = 1 := by have := h₂ 0 hz; have := r₂.isLt; omega
  have cover : ∀ (a : Fin 3) (b : Fin 5) (c : Fin 7),
      ∃ i ∈ ({2,4,6,8,10} : Finset ℕ), i%2 ≠ 1 ∧ i%3 ≠ a.val ∧ i%5 ≠ b.val ∧ i%7 ≠ c.val := by decide
  obtain ⟨i,hi,e₂,e₃,e₅,e₇⟩ := cover r₃ r₅ r₇
  refine ⟨i,hi,fun q hq => ?_⟩
  by_cases hsmall : q < 11
  · have primes : ∀ q ∈ Finset.range 11, Nat.Prime q → q=2 ∨ q=3 ∨ q=5 ∨ q=7 := by decide
    rcases primes q (Finset.mem_range.mpr hsmall) hq with rfl | rfl | rfl | rfl
    · exact enlarged_card r₂ h₂ (by simpa [hr₂] using e₂)
    · exact enlarged_card r₃ h₃ e₃
    · exact enlarged_card r₅ h₅ e₅
    · exact enlarged_card r₇ h₇ e₇
  · have hc := Finset.card_insert_le i d
    exact lt_of_le_of_lt Finset.card_image_le (by omega)

end OMA.R_oeis_a023189_R1_H3_R1
