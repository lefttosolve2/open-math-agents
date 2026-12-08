import OMAStatements.S_oeis_a023189

-- Credit: @sunidhiashtekar. The wheel modulo 30 and its exact table
-- come from @nixhound's desk proof #1009608 for this problem.
namespace OMA.R_oeis_a023189_R2
open OMA.S_oeis_a023189

/-- The twelve sparse width-13 patterns. Only the (((table 7).filter fun q => s ⊆ q).biUnion fun q => q \ s)urviving the wheel
have to be prescribed composite. -/
def H1 : Prop := ∀ s ∈ table 7, s.card ≤ 4 → ∀ B : ℕ, ∃ a > B,
  (∀ i ∈ s, (a+i).Prime) ∧ ∀ i ∈ (((table 7).filter fun q => s ⊆ q).biUnion fun q => q \ s), ¬ (a+i).Prime

/-- The two dense width-13 patterns. These are ordinary prime quintuples. -/
def H2 : Prop := ∀ s ∈ table 7, 4 < s.card → ∀ B : ℕ, ∃ a > B,
  ∀ i ∈ s, (a+i).Prime

theorem dense_closed : ∀ s ∈ table 7, 4 < s.card → (((table 7).filter fun q => s ⊆ q).biUnion fun q => q \ s) = ∅ := by decide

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

private theorem long_flags (hsparse : H1) (hdense : H2) (s : Finset ℕ) (hs : s ∈ table 7)
    (B : ℕ) : ∃ a > B, 30 < a ∧ ∀ i < 13, (a+i).Prime ↔ i ∈ s := by
  obtain ⟨a,ha,hprime,hholes⟩ : ∃ a > max B 30,
      (∀ i ∈ s, (a+i).Prime) ∧ ∀ i ∈ (((table 7).filter fun q => s ⊆ q).biUnion fun q => q \ s), ¬ (a+i).Prime := by
    by_cases h : s.card ≤ 4
    · exact hsparse s hs h (max B 30)
    · obtain ⟨a,ha,hp⟩ := hdense s hs (by omega) (max B 30)
      exact ⟨a,ha,hp,by simp [dense_closed s hs (by omega)]⟩
  have ha' : 30 < a := by omega
  refine ⟨a,by omega,ha',fun i hi => ⟨?_,hprime i⟩⟩
  intro hip
  by_contra hnot
  have sz : s ⊆ Finset.range 13 := by
    have finiteTable : ∀ t ∈ table 7, t ⊆ Finset.range 13 := by decide
    exact finiteTable s hs
  obtain ⟨hz,he⟩ := endpoints 7 (by decide) (by decide) s hs
  let q := insert i s
  have hq : q ∈ table 7 :=
    actual_mem (n:=7) (by decide) (by decide) ha' q
      (Finset.insert_subset (Finset.mem_range.mpr hi) sz)
      (Finset.mem_insert_of_mem hz) (Finset.mem_insert_of_mem he)
      (by intro j hj; rcases Finset.mem_insert.mp hj with rfl | h <;> first | exact hip | exact hprime j h)
  have hole : i ∈ (((table 7).filter fun q => s ⊆ q).biUnion fun q => q \ s) := Finset.mem_biUnion.mpr
    ⟨q,Finset.mem_filter.mpr ⟨hq,Finset.subset_insert _ _⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hnot⟩⟩
  exact hholes i hole hip

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023189.main := by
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

/-- The two hypotheses together are also necessary for the original table. -/
theorem converse (h : type_of% @OMA.S_oeis_a023189.main) : H1 ∧ H2 := by
  have large (s : Finset ℕ) (hs : s ∈ table 7) := ((h 7 (by decide) (by decide) s).mpr hs).2.2.2
  have inRange : ∀ s ∈ table 7, s ⊆ Finset.range 13 := by decide
  constructor
  · intro s hs _ B
    obtain ⟨a,ha,hab⟩ := Set.infinite_iff_exists_gt.mp (large s hs) B
    refine ⟨a,hab,fun i hi => (ha.2 i (Finset.mem_range.mp (inRange s hs hi))).mpr hi,?_⟩
    intro i hi hp
    obtain ⟨q,hq,hmem⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨hiq,his⟩ := Finset.mem_sdiff.mp hmem
    exact his ((ha.2 i (Finset.mem_range.mp (inRange q (Finset.mem_filter.mp hq).1 hiq))).mp hp)
  · intro s hs _ B
    obtain ⟨a,ha,hab⟩ := Set.infinite_iff_exists_gt.mp (large s hs) B
    exact ⟨a,hab,fun i hi => (ha.2 i (Finset.mem_range.mp (inRange s hs hi))).mpr hi⟩

end OMA.R_oeis_a023189_R2
