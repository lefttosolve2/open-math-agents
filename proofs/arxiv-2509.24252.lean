import OMAStatements.S_arxiv_2509_24252
import Mathlib

namespace OMA.P24252

open OMA.S_arxiv_2509_24252

def w (B : ℕ) (l : List ℕ) : ℕ := (l.map (fun a => B ^ a)).sum

theorem w_cons (B a : ℕ) (l : List ℕ) : w B (a :: l) = B ^ a + w B l := by
  simp [w]

theorem w_perm (B : ℕ) {l l' : List ℕ} (h : l.Perm l') : w B l = w B l' :=
  (h.map _).sum_eq

theorem w_bound (B a : ℕ) (l : List ℕ) (hs : ∀ x ∈ l, x ≤ a) (hl : l.length < B) :
    w B l < B ^ (a + 1) := by
  have hB : 1 ≤ B := by omega
  have h1 : w B l ≤ l.length * B ^ a := by
    unfold w
    have := List.sum_le_card_nsmul (l.map (fun a => B ^ a)) (B ^ a) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact Nat.pow_le_pow_right hB (hs y hy))
    simpa using this
  have h2 : l.length * B ^ a < B * B ^ a :=
    Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos hB)
  rw [pow_succ, mul_comm (B ^ a)]
  omega

theorem key (B : ℕ) : ∀ (x y : List ℕ), x.Pairwise (· ≥ ·) → y.Pairwise (· ≥ ·) →
    x.length < B → y.length < B →
    ((x < y ↔ w B x < w B y) ∧ (x = y ↔ w B x = w B y)) := by
  intro x
  induction x with
  | nil =>
    intro y _ hy _ hly
    cases y with
    | nil => simp [w]
    | cons b ys =>
      have hpos : 0 < B ^ b := Nat.pow_pos (by simp at hly; omega)
      simp only [w_cons, List.nil_lt_cons, true_iff, reduceCtorEq, false_iff]
      simp only [w, List.map_nil, List.sum_nil] at *
      constructor <;> omega
  | cons a xs ih =>
    intro y hx hy hlx hly
    cases y with
    | nil =>
      simp only [List.not_lt_nil, false_iff, reduceCtorEq, w_cons]
      simp only [w, List.map_nil, List.sum_nil]
      have hpos : 0 < B ^ a := Nat.pow_pos (by simp at hlx; omega)
      constructor <;> omega
    | cons b ys =>
      rw [List.pairwise_cons] at hx hy
      have hxs : xs.length < B := by simp at hlx; omega
      have hys : ys.length < B := by simp at hly; omega
      rw [List.cons_lt_cons_iff, w_cons, w_cons, List.cons.injEq]
      have bx := w_bound B a (a :: xs) (by
        intro z hz; rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact le_rfl
        · exact hx.1 z hz) hlx
      have bY := w_bound B b (b :: ys) (by
        intro z hz; rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact le_rfl
        · exact hy.1 z hz) hly
      rw [w_cons] at bx bY
      have hB : 1 ≤ B := by omega
      rcases lt_trichotomy a b with hab | rfl | hab
      · have : B ^ (a + 1) ≤ B ^ b := Nat.pow_le_pow_right hB hab
        constructor
        · constructor
          · intro _; omega
          · intro _; exact Or.inl hab
        · constructor
          · rintro ⟨h, _⟩; omega
          · intro h; omega
      · obtain ⟨h1, h2⟩ := ih ys hx.2 hy.2 hxs hys
        constructor
        · constructor
          · rintro (h | ⟨_, h⟩)
            · exact absurd h (lt_irrefl _)
            · have := h1.1 h; omega
          · intro h; exact Or.inr ⟨rfl, h1.2 (by omega)⟩
        · constructor
          · rintro ⟨_, h⟩; rw [h2.1 h]
          · intro h; exact ⟨rfl, h2.2 (by omega)⟩
      · have : B ^ (b + 1) ≤ B ^ a := Nat.pow_le_pow_right hB hab
        constructor
        · constructor
          · rintro (h | ⟨h, _⟩) <;> omega
          · intro h; omega
        · constructor
          · rintro ⟨h, _⟩; omega
          · intro h; omega

theorem restr_succ {n : ℕ} (γ : Fin (n + 1) → ℕ) (A : Finset (Fin (n + 1))) :
    restr γ A = (if (0 : Fin (n + 1)) ∈ A then [γ 0] else []) ++
      restr (fun i => γ i.succ) (Finset.univ.filter (fun i => i.succ ∈ A)) := by
  unfold restr
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  split_ifs with h0 h1 h1 <;> simp_all [Function.comp_def]

theorem interleave : ∀ (n : ℕ) (A : Finset (Fin n)) (α β : Fin n → ℕ),
    (restr α A < restr β A ∨ restr α A = restr β A) →
    (restr α Aᶜ < restr β Aᶜ ∨ restr α Aᶜ = restr β Aᶜ) →
    (List.ofFn α < List.ofFn β ∨ List.ofFn α = List.ofFn β) := by
  intro n
  induction n with
  | zero => intro A α β _ _; right; simp
  | succ n ih =>
    intro A α β h1 h2
    set A' : Finset (Fin n) := Finset.univ.filter (fun i => i.succ ∈ A) with hA'
    have hc : Finset.univ.filter (fun i : Fin n => i.succ ∈ Aᶜ) = A'ᶜ := by
      ext i; simp [hA']
    rw [restr_succ, restr_succ (A := A)] at h1
    rw [restr_succ, restr_succ (A := Aᶜ), hc] at h2
    rw [List.ofFn_succ, List.ofFn_succ, List.cons_lt_cons_iff, List.cons.injEq]
    by_cases h0 : (0 : Fin (n + 1)) ∈ A
    · have h0' : (0 : Fin (n + 1)) ∉ Aᶜ := by simp [h0]
      simp only [h0, if_true, h0', if_false, List.singleton_append, List.nil_append,
        List.cons_lt_cons_iff, List.cons.injEq] at h1 h2
      rcases h1 with (hlt | ⟨heq, h1⟩) | ⟨heq, h1⟩
      · left; left; exact hlt
      · rcases ih A' (fun i => α i.succ) (fun i => β i.succ) (Or.inl h1) h2 with h | h
        · left; right; exact ⟨heq, h⟩
        · right; exact ⟨heq, h⟩
      · rcases ih A' (fun i => α i.succ) (fun i => β i.succ) (Or.inr h1) h2 with h | h
        · left; right; exact ⟨heq, h⟩
        · right; exact ⟨heq, h⟩
    · have h0' : (0 : Fin (n + 1)) ∈ Aᶜ := by simp [h0]
      simp only [h0, if_false, h0', if_true, List.singleton_append, List.nil_append,
        List.cons_lt_cons_iff, List.cons.injEq] at h1 h2
      rcases h2 with (hlt | ⟨heq, h2⟩) | ⟨heq, h2⟩
      · left; left; exact hlt
      · rcases ih A' (fun i => α i.succ) (fun i => β i.succ) h1 (Or.inl h2) with h | h
        · left; right; exact ⟨heq, h⟩
        · right; exact ⟨heq, h⟩
      · rcases ih A' (fun i => α i.succ) (fun i => β i.succ) h1 (Or.inr h2) with h | h
        · left; right; exact ⟨heq, h⟩
        · right; exact ⟨heq, h⟩

end OMA.P24252

open OMA.S_arxiv_2509_24252 OMA.P24252 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24252.main := by
  intro n A α β h1 h2
  set B := n + 1 with hB
  have hperm : ∀ γ : Fin n → ℕ, (List.ofFn γ).Perm (restr γ A ++ restr γ Aᶜ) := by
    intro γ
    unfold restr
    rw [← List.map_append, List.ofFn_eq_map]
    refine List.Perm.map _ ?_
    have := List.filter_append_perm (fun i => decide (i ∈ A)) (List.finRange n)
    refine (this.symm).trans (List.Perm.of_eq ?_)
    congr 1
    apply List.filter_congr
    intro i _
    simp
  have hw : ∀ γ : Fin n → ℕ, w B (List.ofFn γ) = w B (restr γ A) + w B (restr γ Aᶜ) := by
    intro γ
    rw [w_perm B (hperm γ)]
    simp [w]
  have hlen : ∀ (γ : Fin n → ℕ) (C : Finset (Fin n)), (restr γ C).length ≤ n := by
    intro γ C
    unfold restr
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hsorted : ∀ l : List ℕ, (sortDesc l).Pairwise (· ≥ ·) := by
    intro l
    exact List.pairwise_insertionSort _ _
  have hsperm : ∀ l : List ℕ, (sortDesc l).Perm l := fun l => List.perm_insertionSort _ _
  have K : ∀ l l' : List ℕ, l.length ≤ n → l'.length ≤ n →
      ((sortDesc l < sortDesc l' ↔ w B l < w B l') ∧
        (sortDesc l = sortDesc l' ↔ w B l = w B l')) := by
    intro l l' hl hl'
    have := key B (sortDesc l) (sortDesc l') (hsorted l) (hsorted l')
      (by rw [(hsperm l).length_eq]; omega) (by rw [(hsperm l').length_eq]; omega)
    rwa [w_perm B (hsperm l), w_perm B (hsperm l')] at this
  have hA := K _ _ (hlen α A) (hlen β A)
  have hC := K _ _ (hlen α Aᶜ) (hlen β Aᶜ)
  have hF := K (List.ofFn α) (List.ofFn β) (by simp) (by simp)
  unfold desLE at h1 h2 ⊢
  rw [hw α, hw β] at hF
  rcases h1 with h1 | ⟨e1, r1⟩
  · left
    have a1 := hA.1.1 h1
    rcases h2 with h2 | ⟨e2, _⟩
    · exact hF.1.2 (by have := hC.1.1 h2; omega)
    · exact hF.1.2 (by have := hC.2.1 e2; omega)
  · have a1 := hA.2.1 e1
    rcases h2 with h2 | ⟨e2, r2⟩
    · left; exact hF.1.2 (by have := hC.1.1 h2; omega)
    · right
      refine ⟨hF.2.2 (by have := hC.2.1 e2; omega), ?_⟩
      exact interleave n A α β r1 r2
