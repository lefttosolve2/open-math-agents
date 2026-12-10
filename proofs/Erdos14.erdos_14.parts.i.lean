import FormalConjectures.ErdosProblems.«14»

open Finset
open scoped BigOperators Classical

namespace E14

def P (s : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) := (s ×ˢ s).filter fun p ↦ p.1 + p.2 = n
def D (s : Finset ℕ) (n : ℕ) : Finset ℕ := s.filter fun b ↦ b + b = n
def W (s : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) := (s ×ˢ s).filter fun p ↦ p.1 + 2 * p.2 = n
def Tr (s : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ × ℕ) := (s ×ˢ (s ×ˢ s)).filter fun p ↦ p.1 + p.2.1 + p.2.2 = n
def Uniq (s : Finset ℕ) (n : ℕ) : Prop := ∃ b ∈ s, ∃ c ∈ s, b + c = n ∧ P s n = {(b, c), (c, b)}

lemma mem_P {s : Finset ℕ} {n a b : ℕ} : (a, b) ∈ P s n ↔ a ∈ s ∧ b ∈ s ∧ a + b = n := by simp [P, and_assoc]
lemma mem_W {s : Finset ℕ} {n a b : ℕ} : (a, b) ∈ W s n ↔ a ∈ s ∧ b ∈ s ∧ a + 2 * b = n := by simp [W, and_assoc]
lemma mem_Tr {s : Finset ℕ} {n a b c : ℕ} : (a, b, c) ∈ Tr s n ↔ a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a + b + c = n := by simp [Tr, and_assoc]

lemma uniq_iff (s : Finset ℕ) (n : ℕ) :
    Uniq s n ↔ ∃ b ∈ s, ∃ c ∈ s, b + c = n ∧ ∀ u ∈ s, ∀ v ∈ s, u + v = n → (u = b ∧ v = c) ∨ (u = c ∧ v = b) := by
  constructor
  · rintro ⟨b, hb, c, hc, hs, hp⟩
    refine ⟨b, hb, c, hc, hs, fun u hu v hv huv ↦ ?_⟩
    have hm : (u, v) ∈ P s n := by simp [mem_P, hu, hv, huv]
    rw [hp] at hm; simpa only [mem_insert, mem_singleton, Prod.mk.injEq] using hm
  · rintro ⟨b, hb, c, hc, hs, hu⟩
    refine ⟨b, hb, c, hc, hs, ?_⟩
    ext ⟨u, v⟩; simp only [mem_P, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hus, hvs, hsum⟩; exact hu u hus v hvs hsum
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact ⟨hb, hc, hs⟩; exact ⟨hc, hb, by omega⟩]

lemma P_card_le (s : Finset ℕ) (n : ℕ) : (P s n).card ≤ s.card := by
  refine card_le_card_of_injOn (fun p ↦ p.1) (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1) fun p hp q hq he ↦ ?_
  change p.1 = q.1 at he
  have hp' := (mem_filter.mp hp).2; have hq' := (mem_filter.mp hq).2; exact Prod.ext he (by omega)

lemma uniq_add_diag (s : Finset ℕ) (n : ℕ) (h : Uniq s n) : (P s n).card + (D s n).card = 2 := by
  obtain ⟨b, hb, c, hc, hs, hp⟩ := h
  by_cases hbc : b = c
  · subst c
    have hd : D s n = {b} := by
      ext a; simp only [D, mem_filter, mem_singleton]
      exact ⟨fun ⟨_, he⟩ ↦ by omega, fun he ↦ by subst a; exact ⟨hb, hs⟩⟩
    simp [hp, hd]
  · have hd : D s n = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
      obtain ⟨has, hasm⟩ := mem_filter.mp ha
      have hpr : (a, a) ∈ P s n := by simp [mem_P, has, hasm]
      rw [hp] at hpr; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hpr
      rcases hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    simp [hp, hd, Prod.ext_iff, hbc]

lemma sum_Tr_1 (s : Finset ℕ) (n : ℕ) (f : ℕ → ℕ) (hs : ∀ a ∈ s, a ≤ n) :
    (∑ t ∈ Tr s n, f t.1) = ∑ a ∈ s, f a * (P s (n - a)).card := by
  simp only [Tr, sum_filter, sum_product]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [P, card_eq_sum_ones, sum_filter, sum_product]
  simp only [mul_sum, mul_ite, mul_one, mul_zero]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  have := hs a ha; simp [show a + b + c = n ↔ b + c = n - a by omega]

lemma sum_W_1 (s : Finset ℕ) (n : ℕ) (f : ℕ → ℕ) (hs : ∀ a ∈ s, a ≤ n) :
    (∑ t ∈ W s n, f t.1) = ∑ a ∈ s, f a * (D s (n - a)).card := by
  simp only [W, sum_filter, sum_product]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [D, card_eq_sum_ones, sum_filter]; simp only [mul_sum, mul_ite, mul_one, mul_zero]
  refine sum_congr rfl fun b _ ↦ ?_
  have := hs a ha; simp [show a + 2 * b = n ↔ b + b = n - a by omega]

lemma clean_sum (s : Finset ℕ) (n : ℕ) (f : ℕ → ℕ) (hs : ∀ a ∈ s, a ≤ n) (hu : ∀ a ∈ s, Uniq s (n - a)) :
    (∑ t ∈ Tr s n, f t.1) + (∑ p ∈ W s n, f p.1) = 2 * ∑ a ∈ s, f a := by
  rw [sum_Tr_1 s n f hs, sum_W_1 s n f hs, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun a ha ↦ by have := uniq_add_diag s (n - a) (hu a ha); nlinarith

lemma clean_tri_mom (s : Finset ℕ) (n : ℕ) (hs : ∀ a ∈ s, a ≤ n) (hu : ∀ a ∈ s, Uniq s (n - a)) :
    3 * (∑ a ∈ s, a) + 3 * (∑ p ∈ W s n, p.2) = n * (s.card + (W s n).card) := by
  have hc := clean_sum s n (fun _ ↦ 1) hs hu
  simp only [sum_const, smul_eq_mul, mul_one] at hc
  have hf := clean_sum s n id hs hu; dsimp only [id] at hf
  have h12 : (∑ t ∈ Tr s n, t.1) = ∑ t ∈ Tr s n, t.2.1 :=
    sum_nbij' (fun p ↦ (p.2.1, p.1, p.2.2)) (fun p ↦ (p.2.1, p.1, p.2.2))
      (fun ⟨a, b, c⟩ hp ↦ by obtain ⟨ha, hb, hc, he⟩ := mem_Tr.mp hp; exact mem_Tr.mpr ⟨hb, ha, hc, by dsimp at *; omega⟩)
      (fun ⟨a, b, c⟩ hp ↦ by obtain ⟨ha, hb, hc, he⟩ := mem_Tr.mp hp; exact mem_Tr.mpr ⟨hb, ha, hc, by dsimp at *; omega⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h13 : (∑ t ∈ Tr s n, t.1) = ∑ t ∈ Tr s n, t.2.2 :=
    sum_nbij' (fun p ↦ (p.2.2, p.2.1, p.1)) (fun p ↦ (p.2.2, p.2.1, p.1))
      (fun ⟨a, b, c⟩ hp ↦ by obtain ⟨ha, hb, hc, he⟩ := mem_Tr.mp hp; exact mem_Tr.mpr ⟨hc, hb, ha, by dsimp at *; omega⟩)
      (fun ⟨a, b, c⟩ hp ↦ by obtain ⟨ha, hb, hc, he⟩ := mem_Tr.mp hp; exact mem_Tr.mpr ⟨hc, hb, ha, by dsimp at *; omega⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have htot : (∑ t ∈ Tr s n, (t.1 + t.2.1 + t.2.2)) = n * (Tr s n).card := by
    calc _ = ∑ _t ∈ Tr s n, n := sum_congr rfl fun t ht ↦ (mem_filter.mp ht).2
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  simp only [sum_add_distrib] at htot
  have hw : (∑ p ∈ W s n, p.1) + 2 * (∑ p ∈ W s n, p.2) = n * (W s n).card := by
    rw [mul_sum, ← sum_add_distrib]
    calc _ = ∑ _p ∈ W s n, n := sum_congr rfl fun p hp ↦ (mem_filter.mp hp).2
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  nlinarith

theorem pair_bd (s e tg : Finset ℕ) (hcv : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ tg)
    (hgd : ∀ n ∈ tg, n ∉ e → (P s n).card ≤ 2) :
    s.card * s.card ≤ 2 * tg.card + e.card * s.card := by
  have hfib : s.card * s.card = ∑ n ∈ tg, (P s n).card := by
    simpa only [card_product, P] using card_eq_sum_card_fiberwise
      (fun p hp ↦ hcv p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
  rw [hfib]
  calc _ ≤ ∑ n ∈ tg, (2 + if n ∈ e then s.card else 0) := sum_le_sum fun n hn ↦ by
        by_cases he : n ∈ e
        · simp only [he, if_true]; have := P_card_le s n; omega
        · simp only [he, if_false, add_zero]; exact hgd n hn he
    _ = 2 * tg.card + (tg.filter fun n ↦ n ∈ e).card * s.card := by rw [sum_add_distrib, ← sum_filter]; simp [Nat.mul_comm]
    _ ≤ _ := by have := card_le_card (show tg.filter (fun n ↦ n ∈ e) ⊆ e from fun _ h ↦ (mem_filter.mp h).2); nlinarith

theorem int_pair_bd (s e : Finset ℕ) (X : ℕ) (hs : ∀ a ∈ s, a ≤ X)
    (hgd : ∀ n ≤ 2 * X, n ∉ e → (P s n).card ≤ 2) :
    s.card * s.card ≤ 4 * X + 2 + e.card * s.card := by
  have h := pair_bd s e (range (2 * X + 1))
    (fun a ha b hb ↦ mem_range.mpr (by have := hs a ha; have := hs b hb; omega))
    fun n hn he ↦ hgd n (by simpa using hn) he
  simp only [card_range] at h; omega

theorem prog_pair_bd (s e : Finset ℕ) (X p r : ℕ) (hs : ∀ a ∈ s, a ≤ X)
    (hres : ∀ a ∈ s, a % p = r) (hgd : ∀ n, n ∉ e → (P s n).card ≤ 2) :
    s.card * s.card ≤ 4 * (X / p) + 2 + e.card * s.card := by
  let tg := (range (2 * (X / p) + 1)).image fun q ↦ p * q + 2 * r
  have hcv : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ tg := fun a ha b hb ↦ mem_image.mpr ⟨a / p + b / p,
    mem_range.mpr (by have := Nat.div_le_div_right (c := p) (hs a ha); have := Nat.div_le_div_right (c := p) (hs b hb); omega),
    by have h1 := Nat.mod_add_div a p; have h2 := Nat.mod_add_div b p; rw [hres a ha] at h1; rw [hres b hb] at h2; nlinarith⟩
  have h := pair_bd s e tg hcv fun n _ he ↦ hgd n he
  have hc : tg.card ≤ 2 * (X / p) + 1 := card_image_le.trans_eq (card_range _)
  nlinarith

lemma P_mono {s t : Finset ℕ} (h : t ⊆ s) (n : ℕ) : P t n ⊆ P s n := fun ⟨_, _⟩ hp ↦
  let ⟨ha, hb, hn⟩ := mem_P.mp hp; mem_P.mpr ⟨h ha, h hb, hn⟩

lemma clean_zero (s : Finset ℕ) (n : ℕ) (hs : ∀ a ∈ s, a ≤ n) (hu : ∀ a ∈ s, Uniq s (n - a))
    (hg : (W s n).card = 0) : 3 * (∑ a ∈ s, a) = n * s.card := by
  simpa only [card_eq_zero.mp hg, sum_empty, mul_zero, add_zero, card_empty] using clean_tri_mom s n hs hu

lemma clean_one (s : Finset ℕ) (n : ℕ) (hs : ∀ a ∈ s, a ≤ n) (hu : ∀ a ∈ s, Uniq s (n - a))
    (hg : (W s n).card = 1) : ∃ b ∈ s, 3 * (∑ a ∈ s, a) + 3 * b = n * (s.card + 1) := by
  obtain ⟨p, hp⟩ := card_eq_one.mp hg
  have hm : p ∈ W s n := by rw [hp]; simp
  refine ⟨p.2, (mem_product.mp (mem_filter.mp hm).1).2, ?_⟩
  simpa only [hp, sum_singleton, card_singleton] using clean_tri_mom s n hs hu

def dil (c : ℕ) (s : Finset ℕ) : Finset ℕ := s.image fun a ↦ c * a

lemma card_dil (c : ℕ) (hc : 0 < c) (s : Finset ℕ) : (dil c s).card = s.card :=
  card_image_of_injective _ fun _ _ h ↦ by nlinarith

lemma P_dil (c : ℕ) (hc : 0 < c) (s : Finset ℕ) (n : ℕ) :
    P (dil c s) (c * n) = (P s n).image fun p ↦ (c * p.1, c * p.2) := by
  ext ⟨u, v⟩; simp only [mem_P, dil, mem_image]
  constructor
  · rintro ⟨⟨a, ha, hau⟩, ⟨b, hb, hbv⟩, he⟩
    exact ⟨(a, b), mem_P.mpr ⟨ha, hb, by nlinarith⟩, Prod.ext hau hbv⟩
  · rintro ⟨⟨a, b⟩, hp, he⟩
    obtain ⟨ha, hb, hn⟩ := mem_P.mp hp
    have hau : c * a = u := congrArg Prod.fst he
    have hbv : c * b = v := congrArg Prod.snd he
    exact ⟨⟨a, ha, hau⟩, ⟨b, hb, hbv⟩, by nlinarith⟩

lemma dil_good (c : ℕ) (hc : 0 < c) (s e : Finset ℕ) (hgd : ∀ n, n ∉ e → (P s n).card ≤ 2) :
    ∀ n, n ∉ dil c e → (P (dil c s) n).card ≤ 2 := fun n hn ↦ by
  by_cases he : P (dil c s) n = ∅
  · simp [he]
  · obtain ⟨⟨u, v⟩, hp⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨hu, hv, huv⟩ := mem_P.mp hp
    obtain ⟨a, ha, hau⟩ := mem_image.mp hu; obtain ⟨b, hb, hbv⟩ := mem_image.mp hv
    have hs : c * (a + b) = n := by nlinarith
    have hcP : (P (dil c s) (c * (a + b))).card = (P s (a + b)).card := by
      rw [P_dil c hc s (a + b)]
      exact card_image_of_injective _ fun p q hq ↦ Prod.ext
        (by have := congrArg Prod.fst hq; dsimp at this; nlinarith)
        (by have := congrArg Prod.snd hq; dsimp at this; nlinarith)
    rw [← hs, hcP]; exact hgd (a + b) fun hab ↦ hn (mem_image.mpr ⟨a + b, hab, hs⟩)

theorem lin_tgt_bd (s e u : Finset ℕ) (b : ℕ → ℕ) (X H q : ℕ) (hq : 0 < q)
    (hs : ∀ a ∈ s, a ≤ X) (hgd : ∀ n, n ∉ e → (P s n).card ≤ 2)
    (hb : ∀ n ∈ u, b n ∈ s) (hmom : ∀ n ∈ u, 3 * H + 3 * b n = n * q) :
    u.card * u.card ≤ 4 * ((3 * X) / q) + 2 + e.card * u.card := by
  by_cases he : u = ∅
  · simp [he]
  obtain ⟨n₀, hn₀⟩ := nonempty_iff_ne_empty.mpr he
  let t := u.image b
  have ht : t ⊆ s := fun a ha ↦ let ⟨n, hn, heq⟩ := mem_image.mp ha; heq ▸ hb n hn
  have hcard : t.card = u.card := card_image_of_injOn fun n₁ hn₁ n₂ hn₂ heq ↦ by
    have := hmom n₁ hn₁; have := hmom n₂ hn₂; nlinarith
  have hbd : ∀ a ∈ dil 3 t, a ≤ 3 * X := fun a ha ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha; have := hs v (ht hv); omega
  have hres : ∀ a ∈ dil 3 t, a % q = (3 * b n₀) % q := fun a ha ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha; obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    have hm1 := hmom n hn; have hm2 := hmom n₀ hn₀
    have heq : Nat.ModEq q (3 * H + 3 * b n) (3 * H + 3 * b n₀) := by rw [hm1, hm2]; simp [Nat.ModEq]
    exact Nat.ModEq.add_left_cancel' (3 * H) heq
  simpa only [card_dil 3 (by decide), hcard] using prog_pair_bd (dil 3 t) (dil 3 e) (3 * X) q
    ((3 * b n₀) % q) hbd hres (dil_good 3 (by decide) t e fun n hn ↦ (card_le_card (P_mono ht n)).trans (hgd n hn))

def ini (s : Finset ℕ) (n : ℕ) : Finset ℕ := s.filter fun a ↦ a ≤ n

lemma ini_mono (s : Finset ℕ) {n m : ℕ} (h : n ≤ m) : ini s n ⊆ ini s m := fun _ ha ↦
  let ⟨has, han⟩ := mem_filter.mp ha; mem_filter.mpr ⟨has, han.trans h⟩

lemma P_ini (s : Finset ℕ) (n m : ℕ) (h : m ≤ n) : P (ini s n) m = P s m := by
  ext ⟨a, b⟩; simp only [mem_P, ini, mem_filter]
  exact ⟨fun ⟨⟨ha, _⟩, ⟨hb, _⟩, he⟩ ↦ ⟨ha, hb, he⟩, fun ⟨ha, hb, he⟩ ↦ ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩, he⟩⟩

lemma W_ini (s : Finset ℕ) (n : ℕ) : W (ini s n) n = W s n := by
  ext ⟨a, b⟩; simp only [mem_W, ini, mem_filter]
  exact ⟨fun ⟨⟨ha, _⟩, ⟨hb, _⟩, he⟩ ↦ ⟨ha, hb, he⟩, fun ⟨ha, hb, he⟩ ↦ ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩, he⟩⟩

lemma uniq_ini (s : Finset ℕ) (n m : ℕ) (hm : m ≤ n) (h : Uniq s m) : Uniq (ini s n) m := by
  obtain ⟨a, ha, b, hb, hab, hp⟩ := h
  refine ⟨a, mem_filter.mpr ⟨ha, by omega⟩, b, mem_filter.mpr ⟨hb, by omega⟩, hab, ?_⟩
  rwa [P_ini s n m hm]

def drt (s e : Finset ℕ) : Finset ℕ := (s ×ˢ e).image fun p ↦ p.1 + p.2

lemma ini_clean (s e : Finset ℕ) (X n : ℕ) (hcov : ∀ m ≤ X, m ∉ e → Uniq s m)
    (hn : n ≤ X) (hcl : n ∉ drt s e) : ∀ a ∈ ini s n, Uniq (ini s n) (n - a) := fun a ha ↦ by
  obtain ⟨has, han⟩ := mem_filter.mp ha
  exact uniq_ini s n (n - a) (Nat.sub_le _ _) (hcov (n - a) (by omega) fun hna ↦
    hcl (mem_image.mpr ⟨(a, n - a), mem_product.mpr ⟨has, hna⟩, by dsimp; omega⟩))

theorem ini_low (s e : Finset ℕ) (X n : ℕ) (hcov : ∀ m ≤ X, m ∉ e → Uniq s m) (hn : n ≤ X) :
    n + 1 ≤ (ini s n).card * (ini s n).card + e.card := by
  let t := ini s n; let sums := (t ×ˢ t).image fun p ↦ p.1 + p.2
  have hcv : range (n + 1) ⊆ sums ∪ e := fun m hm ↦ by
    have hmn : m ≤ n := by simpa using hm
    by_cases he : m ∈ e
    · exact mem_union_right _ he
    · obtain ⟨a, ha, b, hb, hab, _⟩ := uniq_ini s n m hmn (hcov m (hmn.trans hn) he)
      exact mem_union_left _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, hab⟩)
  have h1 := card_le_card hcv; have h2 := card_union_le sums e
  have h3 : sums.card ≤ t.card * t.card := card_image_le.trans_eq (card_product _ _)
  simp only [card_range] at h1; change n + 1 ≤ t.card * t.card + e.card; omega

lemma quad_bd (k m L : ℕ) (h : k * k ≤ L * L + m * k) : k ≤ m + L := by
  by_contra hnot
  have he := Nat.sub_add_cancel (by omega : m ≤ k)
  have hs := Nat.mul_self_le_mul_self (by omega : L + 1 ≤ k - m); nlinarith

lemma sc_card_up (T k e : ℕ) (hT : 1000000 ≤ T) (he : 1000 * e ≤ T ^ 2)
    (hk : k * k ≤ 4 * T ^ 4 + 2 + e * k) : k ≤ 3 * T ^ 2 := by
  have h := quad_bd k e (2 * T ^ 2 + 1) (by nlinarith); nlinarith

lemma sc_ini_lo (T K e n : ℕ) (_ : 1000000 ≤ T) (he : 1000 * e ≤ T ^ 2)
    (hn : T ^ 4 / 1000 < n) (hK : n + 1 ≤ K * K + e) : T ^ 2 ≤ 32 * (K + 1) := by
  have hn' : T ^ 4 < 1000 * n := by omega
  by_contra hnot
  have hsq := Nat.mul_self_le_mul_self (by omega : 32 * (K + 1) ≤ T ^ 2)
  have hlg := Nat.mul_le_mul_right (T ^ 2) (by nlinarith : 1000000 ≤ T ^ 2); nlinarith

lemma sc_one_bd (T q e d : ℕ) (hT : 1000000 ≤ T) (hq : T ^ 2 ≤ 32 * q)
    (hd : d * d ≤ 4 * ((3 * T ^ 4) / q) + 2 + e * d) : d ≤ e + 20 * T := by
  have hmul := Nat.mul_le_mul_right (3 * T ^ 2) hq
  have hdiv : (3 * T ^ 4) / q ≤ 96 * T ^ 2 := Nat.div_le_of_le_mul (by nlinarith)
  exact quad_bd d e (20 * T) (by nlinarith)

theorem fixed_ini_low (s e u : Finset ℕ) (T K : ℕ) (hT : 1000000 ≤ T) (he : 1000 * e.card ≤ T ^ 2)
    (hs : ∀ a ∈ s, a ≤ T ^ 4) (hgd : ∀ n, n ∉ e → (P s n).card ≤ 2)
    (hcov : ∀ n ≤ T ^ 4, n ∉ e → Uniq s n)
    (hu : ∀ n ∈ u, T ^ 4 / 1000 < n ∧ n ≤ T ^ 4 ∧ n ∉ drt s e ∧ (W s n).card ≤ 1 ∧ (ini s n).card = K) :
    u.card ≤ 1 + e.card + 20 * T := by
  by_cases hem : u = ∅
  · simp [hem]
  obtain ⟨n₀, hn₀⟩ := nonempty_iff_ne_empty.mpr hem
  obtain ⟨hlo₀, hhi₀, _, _, hK₀⟩ := hu n₀ hn₀
  let t := ini s n₀; let H := ∑ a ∈ t, a
  have htEq : ∀ n ∈ u, ini s n = t := fun n hn ↦ by
    rcases le_total n n₀ with h | h
    · exact eq_of_subset_of_card_le (ini_mono s h) ((hu n hn).2.2.2.2.trans hK₀.symm).ge
    · exact (eq_of_subset_of_card_le (ini_mono s h) ((hu n hn).2.2.2.2.trans hK₀.symm).le).symm
  have hKl : n₀ + 1 ≤ K * K + e.card := by simpa only [hK₀] using ini_low s e (T ^ 4) n₀ hcov hhi₀
  have hq := sc_ini_lo T K e.card n₀ hT he hlo₀ hKl
  let u₀ := u.filter fun n ↦ (W s n).card = 0; let u₁ := u.filter fun n ↦ (W s n).card = 1
  have hz : ∀ n ∈ u₀, 3 * H = n * K := fun n hn ↦ by
    obtain ⟨hnu, hg⟩ := mem_filter.mp hn; obtain ⟨_, hhi, hcl, _, _⟩ := hu n hnu
    have hm := clean_zero (ini s n) n (fun _ ha ↦ (mem_filter.mp ha).2)
      (ini_clean s e (T ^ 4) n hcov hhi hcl) (by rwa [W_ini])
    rw [htEq n hnu, hK₀] at hm; exact hm
  have hc₀ : u₀.card ≤ 1 := card_le_one.mpr fun n hn m hm ↦ by
    have := hz n hn; have := hz m hm
    have : 0 < K := by
      by_contra!
      have : K = 0 := by omega
      subst K; nlinarith
    nlinarith
  have hch : ∀ n, ∃ b, n ∈ u₁ → b ∈ s ∧ 3 * H + 3 * b = n * (K + 1) := fun n ↦ by
    by_cases hn : n ∈ u₁
    · obtain ⟨hnu, hg⟩ := mem_filter.mp hn; obtain ⟨_, hhi, hcl, _, _⟩ := hu n hnu
      obtain ⟨b, hb, hm⟩ := clean_one (ini s n) n (fun _ ha ↦ (mem_filter.mp ha).2)
        (ini_clean s e (T ^ 4) n hcov hhi hcl) (by rwa [W_ini])
      refine ⟨b, fun _ ↦ ⟨(mem_filter.mp hb).1, ?_⟩⟩
      rw [htEq n hnu, hK₀] at hm; exact hm
    · exact ⟨0, fun h ↦ (hn h).elim⟩
  choose b hb using hch
  have hc₁ := sc_one_bd T (K + 1) e.card u₁.card hT hq
    (lin_tgt_bd s e u₁ b (T ^ 4) H (K + 1) (by omega) hs hgd (fun n hn ↦ (hb n hn).1) fun n hn ↦ (hb n hn).2)
  have hcv : u ⊆ u₀ ∪ u₁ := fun n hn ↦ by
    have := (hu n hn).2.2.2.1
    rcases (by omega : (W s n).card = 0 ∨ (W s n).card = 1) with hz | ho
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, hz⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, ho⟩)
  have hcu := (card_le_card hcv).trans (card_union_le _ _); omega

def lowT (s : Finset ℕ) (X : ℕ) : Finset ℕ := (range (X + 1)).filter fun n ↦ (W s n).card ≤ 1

theorem low_density (s e : Finset ℕ) (T : ℕ) (hT : 1000000 ≤ T) (he : 1000 * e.card ≤ T ^ 2)
    (hs : ∀ a ∈ s, a ≤ T ^ 4) (hgd : ∀ n, n ∉ e → (P s n).card ≤ 2)
    (hcov : ∀ n ≤ T ^ 4, n ∉ e → Uniq s n) : 100 * (lowT s (T ^ 4)).card ≤ T ^ 4 := by
  let u := (lowT s (T ^ 4)).filter fun n ↦ T ^ 4 / 1000 < n ∧ n ∉ drt s e
  have hk := sc_card_up T s.card e.card hT he (int_pair_bd s e (T ^ 4) hs fun n _ hn ↦ hgd n hn)
  have hfib : u.card = ∑ K ∈ range (s.card + 1), (u.filter fun n ↦ (ini s n).card = K).card :=
    card_eq_sum_card_fiberwise fun n _ ↦ mem_range.mpr (Nat.lt_succ_of_le (card_le_card fun _ ha ↦ (mem_filter.mp ha).1))
  have hfb : ∀ K ∈ range (s.card + 1), (u.filter fun n ↦ (ini s n).card = K).card ≤ 1 + e.card + 20 * T := fun K _ ↦
    fixed_ini_low s e _ T K hT he hs hgd hcov fun n hn ↦ by
      obtain ⟨hnu, hcd⟩ := mem_filter.mp hn; obtain ⟨hnl, hlo, hcl⟩ := mem_filter.mp hnu
      obtain ⟨hnr, hg⟩ := mem_filter.mp hnl; exact ⟨hlo, by simpa using hnr, hcl, hg, hcd⟩
  have hu : u.card ≤ (s.card + 1) * (1 + e.card + 20 * T) :=
    hfib ▸ (sum_le_sum hfb).trans (by simp)
  have hcv : lowT s (T ^ 4) ⊆ (range (T ^ 4 / 1000 + 1) ∪ drt s e) ∪ u := fun n hn ↦ by
    by_cases hlo : n ≤ T ^ 4 / 1000
    · exact mem_union_left _ (mem_union_left _ (by simpa using hlo))
    · by_cases hc : n ∈ drt s e
      · exact mem_union_left _ (mem_union_right _ hc)
      · exact mem_union_right _ (mem_filter.mpr ⟨hn, by omega, hc⟩)
  have hc₁ := card_le_card hcv; have hc₂ := card_union_le (range (T ^ 4 / 1000 + 1) ∪ drt s e) u
  have hc₃ := card_union_le (range (T ^ 4 / 1000 + 1)) (drt s e); simp only [card_range] at hc₃
  have hc₄ : (drt s e).card ≤ s.card * e.card := card_image_le.trans_eq (card_product _ _)
  have hd : (lowT s (T ^ 4)).card ≤ T ^ 4 / 1000 + 1 + s.card * e.card + (s.card + 1) * (1 + e.card + 20 * T) := by omega
  have hk₁ := Nat.mul_le_mul_right e.card hk
  have hk₂ := Nat.mul_le_mul_right (1 + e.card + 20 * T) (Nat.add_le_add_right hk 1)
  have he₁ := Nat.mul_le_mul_right (6 * T ^ 2 + 1) he
  have hdiv : 1000 * (T ^ 4 / 1000) ≤ T ^ 4 := by omega
  have hlg₁ := Nat.mul_le_mul_right (T ^ 3) (by omega : 60000 ≤ T)
  have hlg₂ := Nat.mul_le_mul_right (T ^ 2) (by nlinarith : 3001 ≤ T ^ 2)
  have hlg₃ := Nat.mul_le_mul_right (T ^ 2) (by nlinarith : 1000000 ≤ T ^ 2)
  nlinarith

def gen (s : Finset ℕ) (z : ℝ) : ℝ := ∑ a ∈ s, z ^ a

lemma gen_prod (k : ℕ) (s : Finset ℕ) (X : ℕ) (z : ℝ) (hs : ∀ a ∈ s, a ≤ X) :
    gen s z * gen s (z ^ k) =
      ∑ n ∈ range ((k + 1) * X + 1), (((s ×ˢ s).filter fun p ↦ p.1 + k * p.2 = n).card : ℝ) * z ^ n := by
  have hcv : ∀ p ∈ s ×ˢ s, p.1 + k * p.2 ∈ range ((k + 1) * X + 1) := fun p hp ↦ by
    obtain ⟨ha, hb⟩ := mem_product.mp hp; have := hs p.1 ha; have := hs p.2 hb
    simp only [mem_range]; nlinarith
  calc _ = ∑ p ∈ s ×ˢ s, z ^ (p.1 + k * p.2) := by
        simp only [gen, sum_mul_sum, sum_product, pow_add, pow_mul]
    _ = ∑ n ∈ range ((k + 1) * X + 1), ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 + k * p.2 = n), z ^ (p.1 + k * p.2) :=
        (sum_fiberwise_of_maps_to hcv fun p : ℕ × ℕ ↦ z ^ (p.1 + k * p.2)).symm
    _ = _ := sum_congr rfl fun n _ ↦
        (sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]).trans (by simp)

lemma geom_up (z : ℝ) (N : ℕ) (hz : 0 ≤ z) (hz1 : z < 1) : (∑ n ∈ range N, z ^ n) ≤ 1 / (1 - z) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 - z)).mpr; rw [geom_sum_mul_neg]; linarith [pow_nonneg hz N]

theorem gen_up (s e : Finset ℕ) (X : ℕ) (z : ℝ) (hs : ∀ a ∈ s, a ≤ X)
    (hgd : ∀ n, n ∉ e → (P s n).card ≤ 2) (hz : 0 ≤ z) (hz1 : z < 1) :
    gen s z ^ 2 ≤ 2 / (1 - z) + (e.card : ℝ) * s.card := by
  have hsq : gen s z ^ 2 = ∑ n ∈ range (2 * X + 1), ((P s n).card : ℝ) * z ^ n := by
    simpa [pow_two, one_mul, P] using gen_prod 1 s X z hs
  rw [hsq]
  have ht : ∀ n ∈ range (2 * X + 1), ((P s n).card : ℝ) * z ^ n ≤ 2 * z ^ n + if n ∈ e then (s.card : ℝ) else 0 := fun n _ ↦ by
    have h0 := pow_nonneg hz n; have h1 : z ^ n ≤ 1 := pow_le_one₀ hz hz1.le
    by_cases he : n ∈ e
    · simp only [he, if_true]; have hc : ((P s n).card : ℝ) ≤ s.card := by exact_mod_cast P_card_le s n
      have hc0 : (0 : ℝ) ≤ (P s n).card := by positivity
      nlinarith
    · simp only [he, if_false, add_zero]; have hc : ((P s n).card : ℝ) ≤ 2 := by exact_mod_cast hgd n he
      nlinarith
  have hsm := sum_le_sum ht
  rw [sum_add_distrib, ← mul_sum, ← sum_filter] at hsm; simp only [sum_const, nsmul_eq_mul] at hsm
  have hc : (((range (2 * X + 1)).filter fun n ↦ n ∈ e).card : ℝ) ≤ e.card := by
    exact_mod_cast card_le_card (fun _ hn ↦ (mem_filter.mp hn).2)
  have hg := geom_up z (2 * X + 1) hz hz1
  have hp := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ s.card)
  simp only [div_eq_mul_inv, one_mul] at hg ⊢; nlinarith

theorem gen_lo (s : Finset ℕ) (X : ℕ) (z : ℝ) (hs : ∀ a ∈ s, a ≤ X) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    2 * (∑ n ∈ range X, z ^ n) ≤ gen s z * gen s (z ^ 2) + 2 * (lowT s X).card := by
  have ht : ∀ n ∈ range X, 2 * z ^ n ≤ ((W s n).card : ℝ) * z ^ n + if n ∈ lowT s X then 2 else 0 := fun n hn ↦ by
    have h0 := pow_nonneg hz n; have h1 : z ^ n ≤ 1 := pow_le_one₀ hz hz1
    have hc0 : (0 : ℝ) ≤ (W s n).card := by positivity
    by_cases hl : n ∈ lowT s X
    · simp only [hl, if_true]; nlinarith
    · have hgn : 2 ≤ (W s n).card := by
        have hnX : n ∈ range (X + 1) := mem_range.mpr (by have := mem_range.mp hn; omega)
        have hnle : ¬ (W s n).card ≤ 1 := fun hg ↦ hl (mem_filter.mpr ⟨hnX, hg⟩)
        omega
      have hgr : (2 : ℝ) ≤ (W s n).card := by exact_mod_cast hgn
      simp only [hl, if_false, add_zero]; exact mul_le_mul_of_nonneg_right hgr h0
  have hsm := sum_le_sum ht
  rw [← mul_sum, sum_add_distrib, ← sum_filter] at hsm; simp only [sum_const, nsmul_eq_mul] at hsm
  have hc : (((range X).filter fun n ↦ n ∈ lowT s X).card : ℝ) ≤ (lowT s X).card := by
    exact_mod_cast card_le_card (fun _ hn ↦ (mem_filter.mp hn).2)
  have hsb : (∑ n ∈ range X, ((W s n).card : ℝ) * z ^ n) ≤ gen s z * gen s (z ^ 2) := by
    have hgw : gen s z * gen s (z ^ 2) = ∑ n ∈ range (3 * X + 1), ((W s n).card : ℝ) * z ^ n := by
      simpa [W] using gen_prod 2 s X z hs
    rw [hgw]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ ↦ by positivity
  nlinarith

lemma rat_pt (X : ℕ) (hX : 1000 ≤ X) :
    let z : ℝ := 1 - 4 / (X : ℝ); 0 < z ∧ z < 1 ∧ z ^ X ≤ 1 / 5 := by
  have hx : (1000 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  let z : ℝ := 1 - 4 / (X : ℝ)
  have ha1 : (4 : ℝ) / (X : ℝ) < 1 := (div_lt_one hx0).mpr (by linarith)
  have hz0 : 0 < z := by dsimp [z]; linarith
  have hz1 : z < 1 := by dsimp [z]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hx0]
  refine ⟨hz0, hz1, ?_⟩
  have hrc : 1 + 4 / (X : ℝ) ≤ z⁻¹ := by
    rw [inv_eq_one_div]; exact (le_div_iff₀ hz0).mpr (by dsimp [z]; nlinarith [sq_nonneg ((4 : ℝ) / (X : ℝ))])
  have hber := one_add_mul_le_pow (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hx0] : (-2 : ℝ) ≤ 4 / (X : ℝ)) X
  rw [show (X : ℝ) * (4 / (X : ℝ)) = 4 by field_simp] at hber
  have h5 : (5 : ℝ) ≤ (z ^ X)⁻¹ := by
    rw [← inv_pow]; linarith [pow_le_pow_left₀ (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hx0] : (0 : ℝ) ≤ 1 + 4 / (X : ℝ)) hrc X]
  rw [inv_eq_one_div] at h5; linarith [(le_div_iff₀ (pow_pos hz0 X)).mp h5]

lemma geom_rat_pt (X : ℕ) (hX : 1000 ≤ X) :
    let z : ℝ := 1 - 4 / (X : ℝ); (2 / 5 : ℝ) * X ≤ 2 * ∑ n ∈ range X, z ^ n := by
  let z : ℝ := 1 - 4 / (X : ℝ); have hx : (1000 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨_, _, hp⟩ := rat_pt X hX
  have hfac : (1 - z) * (X : ℝ) = 4 := by dsimp [z]; field_simp; ring
  have hgm : 4 * ∑ n ∈ range X, z ^ n = (1 - z ^ X) * (X : ℝ) := by
    calc _ = (∑ n ∈ range X, z ^ n) * ((1 - z) * (X : ℝ)) := by rw [hfac]; ring
      _ = _ := by rw [← mul_assoc, geom_sum_mul_neg]
  have := mul_le_mul_of_nonneg_right hp (by linarith : (0 : ℝ) ≤ X)
  change (2 / 5 : ℝ) * X ≤ 2 * ∑ n ∈ range X, z ^ n; nlinarith

lemma prod_rat_pt (X : ℕ) (hX : 1000 ≤ X) (F G c : ℝ) (hc : c ≤ (3 / 1000 : ℝ) * X)
    (hF : F ^ 2 ≤ 2 / (1 - (1 - 4 / (X : ℝ))) + c) (hG : G ^ 2 ≤ 2 / (1 - (1 - 4 / (X : ℝ)) ^ 2) + c) :
    F * G < (37 / 100 : ℝ) * X := by
  have hx : (1000 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hx2 : (0 : ℝ) < (X : ℝ) - 2 := by linarith
  have hf1 : (2 : ℝ) / (1 - (1 - 4 / (X : ℝ))) = (X : ℝ) / 2 := by field_simp; ring
  have hdn : (1 : ℝ) - (1 - 4 / (X : ℝ)) ^ 2 = 8 * ((X : ℝ) - 2) / (X : ℝ) ^ 2 := by field_simp; ring
  have hf2 : (2 : ℝ) / (1 - (1 - 4 / (X : ℝ)) ^ 2) = (X : ℝ) / 4 + (X : ℝ) / (2 * ((X : ℝ) - 2)) := by rw [hdn]; field_simp; ring
  have hr : (X : ℝ) / (2 * ((X : ℝ) - 2)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [hf1] at hF; rw [hf2] at hG
  have hFb : F ^ 2 ≤ (51 / 100 : ℝ) * X := by linarith
  have hGb : G ^ 2 ≤ (26 / 100 : ℝ) * X := by linarith
  have hpr : (F * G) ^ 2 ≤ (51 / 100 : ℝ) * (26 / 100) * (X : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right hFb (sq_nonneg G) |>.trans (mul_le_mul_of_nonneg_left hGb (by positivity))).trans_eq' (by ring) |>.trans_eq (by ring)
  by_contra hnot
  have hnn : 0 ≤ F * G - (37 / 100 : ℝ) * X := by linarith
  have hm := mul_nonneg hnn (by linarith : 0 ≤ F * G + (37 / 100 : ℝ) * X)
  nlinarith

theorem fin_obs (s e : Finset ℕ) (T : ℕ) (hT : 1000000 ≤ T) (hs : ∀ a ∈ s, a ≤ T ^ 4)
    (hgd : ∀ n, n ∉ e → (P s n).card ≤ 2) (hcov : ∀ n ≤ T ^ 4, n ∉ e → Uniq s n) :
    T ^ 2 < 1000 * e.card := by
  by_contra hnot
  have he : 1000 * e.card ≤ T ^ 2 := by omega
  have hk := sc_card_up T s.card e.card hT he (int_pair_bd s e (T ^ 4) hs fun n _ hn ↦ hgd n hn)
  have hd := low_density s e T hT he hs hgd hcov
  have hX : 1000 ≤ T ^ 4 := by
    have : 1000 ≤ T ^ 2 := by nlinarith
    have := Nat.le_mul_self (T ^ 2); nlinarith
  have hXr : (1000 : ℝ) ≤ (T ^ 4 : ℕ) := by exact_mod_cast hX
  let z : ℝ := 1 - 4 / ((T ^ 4 : ℕ) : ℝ)
  obtain ⟨hz0, hz1, _⟩ := rat_pt (T ^ 4) hX
  have hz2 : z ^ 2 < 1 := by have := mul_pos (sub_pos.mpr hz1) (by linarith : 0 < 1 + z); nlinarith
  have hF := gen_up s e (T ^ 4) z hs hgd hz0.le hz1
  have hG := gen_up s e (T ^ 4) (z ^ 2) hs hgd (sq_nonneg z) hz2
  have hep : 1000 * (e.card * s.card) ≤ 3 * T ^ 4 := by
    have := Nat.mul_le_mul_right s.card he; have := Nat.mul_le_mul_right (T ^ 2) hk; nlinarith
  have her : (1000 : ℝ) * ((e.card : ℝ) * s.card) ≤ 3 * (T ^ 4 : ℕ) := by exact_mod_cast hep
  have hc : (e.card : ℝ) * s.card ≤ (3 / 1000 : ℝ) * (T ^ 4 : ℕ) := by linarith
  have hup := prod_rat_pt (T ^ 4) hX (gen s z) (gen s (z ^ 2)) ((e.card : ℝ) * s.card) hc hF hG
  have hlo := gen_lo s (T ^ 4) z hs hz0.le hz1.le
  have hgm := geom_rat_pt (T ^ 4) hX
  have hdr : (100 : ℝ) * (lowT s (T ^ 4)).card ≤ (T ^ 4 : ℕ) := by exact_mod_cast hd
  nlinarith

def allUniqueSums (A : Set ℕ) : Set ℕ :=
  {n | ∃ p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n ∧
    ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ + a₂ = n → (a₁ = p.1 ∧ a₂ = p.2) ∨ (a₁ = p.2 ∧ a₂ = p.1)}

noncomputable def nonUniqueSumCount (A : Set ℕ) (N : ℕ) : ℝ :=
  ((Set.Icc 1 N) \ allUniqueSums A).ncard

noncomputable def sPre (A : Set ℕ) (X : ℕ) : Finset ℕ := (range (X + 1)).filter fun a ↦ a ∈ A
noncomputable def exc (A : Set ℕ) (X : ℕ) : Finset ℕ := (range (X + 1)).filter fun n ↦ n ∉ allUniqueSums A

lemma uniq_set_up (A : Set ℕ) (s : Finset ℕ) (n : ℕ) (hs : ∀ a ∈ s, a ∈ A) (hn : n ∈ allUniqueSums A) :
    (P s n).card ≤ 2 := by
  obtain ⟨⟨b, c⟩, _, _, _, hu⟩ := hn
  have hsb : P s n ⊆ {(b, c), (c, b)} := fun ⟨u, v⟩ hp ↦ by
    obtain ⟨hus, hvs, huv⟩ := mem_P.mp hp
    simpa only [mem_insert, mem_singleton, Prod.mk.injEq] using hu u (hs u hus) v (hs v hvs) huv
  have ht := card_insert_le (b, c) {(c, b)}; simp only [card_singleton] at ht
  exact (card_le_card hsb).trans ht

lemma uniq_set_pre (A : Set ℕ) (X n : ℕ) (hn : n ≤ X) (hu : n ∈ allUniqueSums A) : Uniq (sPre A X) n := by
  obtain ⟨⟨b, c⟩, hb, hc, hbc, hun⟩ := hu
  refine (uniq_iff _ _).mpr ⟨b, mem_filter.mpr ⟨mem_range.mpr (by omega), hb⟩,
    c, mem_filter.mpr ⟨mem_range.mpr (by omega), hc⟩, hbc, fun u hu v hv huv ↦
    hun u (mem_filter.mp hu).2 v (mem_filter.mp hv).2 huv⟩

theorem set_obs (A : Set ℕ) (T : ℕ) (hT : 1000000 ≤ T) :
    ((T ^ 2 : ℕ) : ℝ) < 1000 * (nonUniqueSumCount A (2 * T ^ 4) + 1) := by
  have hs : ∀ a ∈ sPre A (T ^ 4), a ≤ T ^ 4 := fun _ ha ↦ by simpa [sPre] using (mem_filter.mp ha).1
  have hgd : ∀ n, n ∉ exc A (2 * T ^ 4) → (P (sPre A (T ^ 4)) n).card ≤ 2 := fun n hn ↦ by
    by_cases hnx : n ≤ 2 * T ^ 4
    · exact uniq_set_up A _ n (fun _ ha ↦ (mem_filter.mp ha).2) (by by_contra h; exact hn (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩))
    · have hem : P (sPre A (T ^ 4)) n = ∅ := eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hp ↦ by
        obtain ⟨ha, hb, _⟩ := mem_P.mp hp; have := hs a ha; have := hs b hb; omega
      simp [hem]
  have hcv : ∀ n ≤ T ^ 4, n ∉ exc A (2 * T ^ 4) → Uniq (sPre A (T ^ 4)) n := fun n hnx hn ↦
    uniq_set_pre A (T ^ 4) n hnx (by by_contra h; exact hn (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩))
  have hfin : ((T ^ 2 : ℕ) : ℝ) < 1000 * (exc A (2 * T ^ 4)).card := by exact_mod_cast fin_obs (sPre A (T ^ 4)) (exc A (2 * T ^ 4)) T hT hs hgd hcv
  let p := (Icc 1 (2 * T ^ 4)).filter fun n ↦ n ∉ allUniqueSums A
  have hp : (p : Set ℕ) = Set.Icc 1 (2 * T ^ 4) \ allUniqueSums A := by ext n; simp [p]
  have hct : (p.card : ℝ) = nonUniqueSumCount A (2 * T ^ 4) := by rw [nonUniqueSumCount, ← hp, Set.ncard_coe_finset]
  have hsb : exc A (2 * T ^ 4) ⊆ p ∪ {0} := fun n hn ↦ by
    obtain ⟨hnN, hnu⟩ := mem_filter.mp hn
    by_cases hn0 : n = 0
    · exact mem_union_right _ (by simpa using hn0)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by simpa using mem_range.mp hnN⟩, hnu⟩)
  have hcd := (card_le_card hsb).trans (card_union_le _ _); simp only [card_singleton] at hcd
  have hrl : ((exc A (2 * T ^ 4)).card : ℝ) ≤ (p.card : ℝ) + 1 := by exact_mod_cast hcd
  rw [hct] at hrl; linarith

open Erdos14 in
theorem count_mono (A : Set ℕ) {M N : ℕ} (h : M ≤ N) : nonUniqueSumCount A M ≤ nonUniqueSumCount A N := by
  unfold nonUniqueSumCount
  exact_mod_cast Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (Set.Icc_subset_Icc_right h))
    ((Set.finite_Icc 1 N).subset Set.sdiff_subset)

open Erdos14 in
theorem sqrt_le_cnt (A : Set ℕ) (N : ℕ) (hN : 4 * 10 ^ 24 ≤ N) :
    Real.sqrt (N : ℝ) ≤ 12000 * nonUniqueSumCount A N := by
  set M := N / 2; set s := Nat.sqrt M; set T := Nat.sqrt s
  have hs1 : s * s ≤ M := Nat.sqrt_le M; have hT1 : T * T ≤ s := Nat.sqrt_le s
  have hs2 : M < (s + 1) * (s + 1) := Nat.lt_succ_sqrt M; have hT2 : s < (T + 1) * (T + 1) := Nat.lt_succ_sqrt s
  have hsbig : 10 ^ 12 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hTbig : 1000000 ≤ T := Nat.le_sqrt.mpr (by omega)
  have hT4 : T ^ 4 * 2 ≤ N := by
    have : T ^ 4 ≤ M := (show T ^ 4 = (T * T) * (T * T) by ring).symm ▸ le_trans (Nat.mul_le_mul hT1 hT1) hs1
    omega
  have hup : N < 32 * T ^ 4 := by
    have hs3 : s + 1 ≤ (T + 1) * (T + 1) := hT2
    have hM3 : M + 1 ≤ ((T + 1) * (T + 1)) * ((T + 1) * (T + 1)) := by have := Nat.mul_le_mul hs3 hs3; omega
    have h2 : T + 1 ≤ 2 * T := by omega
    have h3 := Nat.mul_le_mul h2 h2; have h4 := Nat.mul_le_mul h3 h3
    have h16 : ((T + 1) * (T + 1)) * ((T + 1) * (T + 1)) ≤ 16 * T ^ 4 :=
      h4.trans_eq (by ring)
    omega
  have hobs := set_obs A T hTbig
  have hmono := count_mono A (M := 2 * T ^ 4) (N := N) (by omega)
  have hTR : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTbig
  have hupR : (N : ℝ) < 32 * (T : ℝ) ^ 4 := by exact_mod_cast hup
  have hobsR : (T : ℝ) ^ 2 < 1000 * (nonUniqueSumCount A (2 * T ^ 4) + 1) := by have := hobs; push_cast at this; exact this
  have hsq : Real.sqrt (N : ℝ) ≤ 6 * (T : ℝ) ^ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hT2big : (1000000 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
  nlinarith

end E14

theorem OMA.solution : type_of% @Erdos14.erdos_14.parts.i := fun A ε hε ↦ by
  refine Asymptotics.IsBigO.of_bound 12000 ?_
  filter_upwards [Filter.eventually_ge_atTop (4 * 10 ^ 24)] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hc0 : 0 ≤ E14.nonUniqueSumCount A N := by unfold E14.nonUniqueSumCount; positivity
  have hpw : (N : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hmn := E14.sqrt_le_cnt A N hN
  have hp0 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - ε) := by positivity
  unfold Erdos14.almostSquareRoot
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0]
  change (N : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 12000 * |E14.nonUniqueSumCount A N|
  rw [abs_of_nonneg hc0]
  linarith [(Real.sqrt_eq_rpow (N : ℝ)).symm]
