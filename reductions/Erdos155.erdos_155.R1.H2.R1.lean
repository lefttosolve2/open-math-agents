import OMAReductions.R_Erdos155_erdos_155_R1

namespace OMA.R_Erdos155_erdos_155_R1_H2_R1

open Filter Erdos155 Finset

/-- A translated interval of length N has the same Sidon upper bound. -/
def H1 : Prop := ∀ (N t : ℕ) (S : Finset ℕ), S ⊆ Icc (t+1) (t+N) →
    IsSidon (S : Set ℕ) → S.card ≤ F N

theorem translate_bound : H1 := by
  intro N t S hs h
  let f := fun x : ℕ => x - t
  have low : ∀ x ∈ S, t < x := fun x hx => (mem_Icc.mp (hs hx)).1
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy he
    dsimp [f] at he
    have := low x hx
    have := low y hy
    omega
  rw [← card_image_of_injOn inj]
  apply le_sup (f := Finset.card)
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := mem_Icc.mp (hs hx)
    apply mem_Icc.mpr
    dsimp [f]
    omega
  · intro a ha b hb c hc d hd he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    have ex := low x hx
    have ey := low y hy
    have ez := low z hz
    have ew := low w hw
    dsimp [f] at he ⊢
    rcases h x hx y hy z hz w hw (by omega) with h' | h' <;> omega

/-- For each fixed pair of unequal boundary gaps, repack all but one mark
into the shorter interval. The threshold may depend on all four offsets. -/
def H2 : Prop := ∀ (k : ℕ) (a b c d : Fin (k+1)), ∀ᶠ N : ℕ in atTop,
    0 < a.val → a.val < b.val → 0 < c.val → c.val < d.val →
    b.val - a.val ≠ d.val - c.val →
    ∀ S : Finset ℕ, S ⊆ Icc 1 (N+k) →
      IsSidon (S : Set ℕ) → a.val ∈ S → b.val ∈ S →
      N+c.val ∈ S → N+d.val ∈ S →
      ∃ T : Finset ℕ, T ⊆ Icc 1 N ∧ IsSidon (T : Set ℕ) ∧ S.card ≤ T.card + 1

private lemma pair_of_large (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (m : ℕ) (small : (S.filter (fun x => ¬ p x)).card ≤ m) (big : m+1 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, p a ∧ p b ∧ a < b := by
  have eq := card_filter_add_card_filter_not (s := S) p
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (show 1 < (S.filter p).card by omega)
  obtain ⟨ha,pa⟩ := mem_filter.mp ha
  obtain ⟨hb,pb⟩ := mem_filter.mp hb
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact ⟨a,ha,b,hb,pa,pb,hl⟩
  · exact ⟨b,hb,a,ha,pb,pa,hl⟩

theorem main : H1 → H2 → OMA.R_Erdos155_erdos_155_R1.H2 := by
  intro h1 h2 k _
  have uniform := eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr fun c => eventually_all.mpr fun d =>
      h2 k a b c d
  filter_upwards [uniform, eventually_ge_atTop k] with N hu hN
  apply Finset.sup_le
  intro S hS
  obtain ⟨hs,h⟩ := mem_filter.mp hS
  replace hs := mem_powerset.mp hs
  by_contra! big
  have bound (x : ℕ) (hx : x ∈ S) := mem_Icc.mp (hs hx)
  obtain ⟨a,ha,b,hb,pa,pb,ab⟩ := pair_of_large S (fun x => x ≤ k) (F N)
    (h1 N k _ (by
      intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      have := bound x hx
      exact mem_Icc.mpr (by omega)) (Set.IsSidon.subset (B := (S : Set ℕ)) h (fun _ hx => (mem_filter.mp hx).1))) big
  obtain ⟨c,hc,d,hd,pc,pd,cd⟩ := pair_of_large S (fun x => N < x) (F N)
    (h1 N 0 _ (by
      intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      have := bound x hx
      exact mem_Icc.mpr (by omega)) (Set.IsSidon.subset (B := (S : Set ℕ)) h (fun _ hx => (mem_filter.mp hx).1))) big
  have ea := bound a ha
  have ed := bound d hd
  have ne : b-a ≠ (d-N)-(c-N) := by
    intro eq
    rcases h a ha b hb d hd c hc (by omega) with e | e <;> omega
  obtain ⟨T,ht,hts,le⟩ := hu ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c-N,by omega⟩ ⟨d-N,by omega⟩
    ea.1 ab (by change 0 < c-N; omega) (by change c-N < d-N; omega) ne S hs h ha hb
    (by simpa [Nat.add_sub_of_le pc.le] using hc) (by simpa [Nat.add_sub_of_le pd.le] using hd)
  have := h1 N 0 T (by simpa using ht) hts
  omega

end OMA.R_Erdos155_erdos_155_R1_H2_R1
