import OMAReductions.R_oeis_a249759_R1

-- Credit: @AndrewG179 (OpenAI assistant). OEIS A249759, term correspondence only.
-- Use the parent reduction's independently proved S_struct and sig2, not its main.
namespace A249759Correspondence
open OMA.S_oeis_a249759 hiding main
open OMA.R_oeis_a249759_R1 hiding main

private def f (p : ℕ) := 2*p-3
private theorem ge3 {p} (hp : p ∈ S) : 3 ≤ p := by
  obtain ⟨e, he, rfl, _⟩ := S_struct p hp
  have h : 2^1 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide) he
  omega

private theorem sigma_eq {p} (hp : p ∈ S) : ArithmeticFunction.sigma 1 (p-1) = f p := by
  obtain ⟨e, he, rfl, _⟩ := S_struct p hp
  rw [Nat.add_sub_cancel, sig2, pow_succ]
  unfold f
  omega

private theorem mem_image {q} : q ∈ A249761 ↔ ∃ p ∈ S, f p = q := by
  constructor
  · rintro ⟨hq,p,hp,eq⟩
    have hs : p ∈ S := ⟨hp,eq.symm ▸ hq⟩
    exact ⟨p,hs,(sigma_eq hs).symm.trans eq⟩
  · rintro ⟨p,hp,rfl⟩
    rw [← sigma_eq hp]
    exact ⟨hp.2,p,hp.1,rfl⟩

private theorem counts {x : ℕ} (hx : x ∈ S) :
    @Nat.count (· ∈ A249761) (Classical.decPred _) (f x) =
    @Nat.count (· ∈ S) (Classical.decPred _) x := by
  classical
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  let T := (Finset.range x).filter (· ∈ S)
  have hT : (Finset.range (f x)).filter (· ∈ A249761) = T.image f := by
    ext z
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hz,hq⟩
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      refine ⟨p,⟨?_,hp⟩,rfl⟩
      unfold f at hz
      omega
    · rintro ⟨p,⟨hpx,hp⟩,rfl⟩
      refine ⟨?_,mem_image.mpr ⟨p,hp,rfl⟩⟩
      have := ge3 hp
      unfold f
      omega
  rw [hT]
  apply Finset.card_image_of_injOn
  intro a ha b hb eq
  have ha3 := ge3 (Finset.mem_filter.mp (show a ∈ T from ha)).2
  have hb3 := ge3 (Finset.mem_filter.mp (show b ∈ T from hb)).2
  unfold f at eq
  omega

end A249759Correspondence

open A249759Correspondence
open OMA.S_oeis_a249759 hiding main

theorem OMA.solution : OMA.R_oeis_a249759_R1.H2 := by
  classical
  intro n
  let p : ℕ → Prop := (· ∈ S)
  let q : ℕ → Prop := (· ∈ A249761)
  change Nat.nth q n = f (Nat.nth p n)
  by_cases hv : ∀ hf : (Set.ofPred p).Finite, n < hf.toFinset.card
  · have hx := Nat.nth_mem n hv
    have hy : q (f (Nat.nth p n)) := mem_image.mpr ⟨_,hx,rfl⟩
    have he : Nat.count q (f (Nat.nth p n)) = n := (counts hx).trans (Nat.count_nth hv)
    exact (congrArg (Nat.nth q) he.symm).trans (Nat.nth_count hy)
  · push Not at hv
    obtain ⟨hf,hn⟩ := hv
    have hzero : Nat.nth p n = 0 := Nat.nth_eq_zero.2 (Or.inr ⟨hf,hn⟩)
    rw [hzero]; change Nat.nth q n = 0
    by_contra hne
    have hqv : ∀ h : (Set.ofPred q).Finite, n < h.toFinset.card := by
      intro h
      by_contra! hbad
      exact hne (Nat.nth_eq_zero.2 (Or.inr ⟨h,hbad⟩))
    obtain ⟨x,hx,he⟩ := mem_image.mp (Nat.nth_mem n hqv)
    have hcount : Nat.count p x = n := by
      rw [← counts hx, he]; exact Nat.count_nth hqv
    have hx' : Nat.nth p n = x := hcount ▸ Nat.nth_count (p := p) hx
    have := ge3 hx
    omega
