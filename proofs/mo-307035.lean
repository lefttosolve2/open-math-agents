import OMAStatements.S_mo_307035

open OMA.S_mo_307035

namespace OMA.P_mo_307035

lemma mem_eq {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (hadd : ∀ s t x, φ (s+t) x = φ s (φ t x)) (p q : PrimeOrbit φ π) (x : X)
    (hp : x ∈ p.val) (hq : x ∈ q.val) : p = q := by
  have key : ∀ r : PrimeOrbit φ π, x ∈ r.val → r.val = Set.range (fun t => φ t x) := by
    intro r hr
    obtain ⟨⟨a, ha, -, -⟩, -⟩ := r.property
    rw [ha] at hr ⊢
    obtain ⟨t, rfl⟩ := hr
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨s - t, ?_⟩
      show φ (s - t) (φ t a) = φ s a
      rw [← hadd, sub_add_cancel]
    · rintro ⟨s, rfl⟩
      exact ⟨s + t, hadd s t a⟩
  exact Subtype.ext ((key p hp).trans (key q hq).symm)

lemma passage_of_mem {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (hadd : ∀ s t x, φ (s+t) x = φ s (φ t x)) (c : PrimeOrbit φ π →₀ ℕ)
    (p : PrimeOrbit φ π) (x : X) (hx : x ∈ p.val) : passage c x = c p := by
  unfold passage
  rw [Finsupp.sum, Finset.sum_eq_single p]
  · rw [if_pos hx]
  · intro q _ hqp
    rw [if_neg]
    intro hq
    exact hqp (mem_eq hadd q p x hq hx)
  · intro hp
    have hp0 : c p = 0 := by
      by_contra h
      exact hp (Finsupp.mem_support_iff.mpr h)
    rw [hp0]
    split_ifs <;> rfl

lemma passage_zero {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (c : PrimeOrbit φ π →₀ ℕ) (x : X) (h : ∀ q, c q ≠ 0 → x ∉ q.val) :
    passage c x = 0 := by
  unfold passage
  apply Finset.sum_eq_zero
  intro q hq
  dsimp only
  rw [if_neg (h q (Finsupp.mem_support_iff.mp hq))]

end OMA.P_mo_307035

theorem OMA.solution : type_of% @OMA.S_mo_307035.main := by
  intro X M φ π h0 hadd w hw hS
  obtain ⟨S, hS⟩ := hS
  classical
  have pt : ∀ p : PrimeOrbit φ π, ∃ x, x ∈ p.val ∧ ∀ y ∈ p.val, w y = w x := by
    intro p
    obtain ⟨⟨a, ha, -, -⟩, -⟩ := p.property
    refine ⟨a, ?_, ?_⟩
    · rw [ha]
      exact ⟨0, h0 a⟩
    · intro y hy
      rw [ha] at hy
      obtain ⟨t, rfl⟩ := hy
      exact hw t a
  choose g hg hgw using pt
  obtain ⟨c, hc⟩ : ∃ c : PrimeOrbit φ π →₀ ℕ, ∀ p, c p = if p ∈ S then w (g p) else 0 :=
    ⟨Finsupp.onFinset S (fun p => if p ∈ S then w (g p) else 0) (by
      intro p hp
      by_contra h
      exact hp (if_neg h)), fun p => rfl⟩
  have hcw : ∀ x, passage c x = w x := by
    intro x
    by_cases hx : w x = 0
    · rw [hx]
      apply OMA.P_mo_307035.passage_zero
      intro q hq hxq
      apply hq
      by_cases hqS : q ∈ S
      · rw [hc, if_pos hqS, ← hgw q x hxq, hx]
      · rw [hc, if_neg hqS]
    · obtain ⟨p, hpS, hxp⟩ := hS x hx
      rw [OMA.P_mo_307035.passage_of_mem hadd c p x hxp, hc, if_pos hpS, hgw p x hxp]
  refine ⟨c, hcw, ?_⟩
  intro c' hc'
  ext p
  have h1 := OMA.P_mo_307035.passage_of_mem hadd c' p (g p) (hg p)
  have h2 := OMA.P_mo_307035.passage_of_mem hadd c p (g p) (hg p)
  rw [← h1, ← h2, hc', hcw]
