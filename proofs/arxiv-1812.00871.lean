import OMAStatements.S_arxiv_1812_00871
import Mathlib

namespace OMA.W181b
open OMA.S_arxiv_1812_00871 Finset

lemma dist_lt {n : ℕ} (a b : Fin n) : distance a b < n := by
  have := a.isLt; have := b.isLt
  unfold distance; split_ifs with h <;> simp only [Fin.le_iff_val_le_val, not_le] at h <;> omega

lemma dist_inj {n : ℕ} (a b c : Fin n) (h : distance a b = distance a c) : b = c := by
  have := a.isLt; have := b.isLt; have := c.isLt
  unfold distance at h; apply Fin.ext
  split_ifs at h with h1 h2 h2 <;> simp only [Fin.le_iff_val_le_val, not_le] at h1 h2 <;> omega

lemma dist_self {n : ℕ} (a : Fin n) : distance a a = 0 := by
  unfold distance; simp

lemma dist_le {n : ℕ} (a b : Fin n) (h : a.val ≤ b.val) : distance a b = b.val - a.val := by
  unfold distance; rw [if_pos (Fin.le_iff_val_le_val.2 h)]

lemma hasHom_self {n : ℕ} (x : Arc n) : hasHom x x := by
  simp [hasHom, dist_self]

lemma forward_inj {n k : ℕ} {t : Fin k → Arc n} (ht : forward t) : Function.Injective t := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact ht i j hl (h ▸ hasHom_self _)
  · exact ht j i hl (h ▸ hasHom_self _)

def S (n : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range (n - 1)).sigma (fun L => range (n - L))

lemma mem_S {n : ℕ} (p : Σ _ : ℕ, ℕ) : p ∈ S n ↔ p.1 < n - 1 ∧ p.2 < n - p.1 := by
  simp [S]

lemma sum_formula (m : ℕ) : ∑ L ∈ range m, (m + 1 - L) = (m + 2).choose 2 - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have : ∑ L ∈ range m, (m + 1 + 1 - L) = ∑ L ∈ range m, ((m + 1 - L) + 1) := by
      apply sum_congr rfl; intro L hL; simp at hL; omega
    rw [this, sum_add_distrib, ih]
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
    have h1 : (m + 1 + 2).choose 2 = (m + 2).choose 1 + (m + 2).choose 2 := Nat.choose_succ_succ _ _
    have h2 : 1 ≤ (m + 2).choose 2 := Nat.choose_pos (by omega)
    rw [h1, Nat.choose_one_right]
    omega

lemma card_S (n : ℕ) (hn : 1 ≤ n) : (S n).card = (n + 1).choose 2 - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [S, card_sigma]
  simp only [card_range]
  simpa using sum_formula m

lemma boundA {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (t : Fin k → Arc n) (ht : forward t) :
    k ≤ (n + 1).choose 2 - 1 := by
  classical
  have hlen : ∀ i, distance (t i).1.1 (t i).1.2 + 1 < n := fun i => (t i).2
  have hfib : ∀ i, (univ.filter (fun j => distance (t j).1.1 (t j).1.2 =
      distance (t i).1.1 (t i).1.2)).Nonempty := fun i => ⟨i, by simp⟩
  let jm : Fin k → Fin k := fun i => (univ.filter (fun j => distance (t j).1.1 (t j).1.2 =
      distance (t i).1.1 (t i).1.2)).max' (hfib i)
  have hjm_len : ∀ i, distance (t (jm i)).1.1 (t (jm i)).1.2 = distance (t i).1.1 (t i).1.2 :=
    fun i => (mem_filter.1 (max'_mem _ (hfib i))).2
  have hjm_ge : ∀ i, i ≤ jm i := fun i => le_max' _ i (by simp)
  have hjm_eq : ∀ i i', distance (t i).1.1 (t i).1.2 = distance (t i').1.1 (t i').1.2 →
      jm i = jm i' := by
    intro i i' h
    simp only [jm, h]
  have ho : ∀ i, distance (t (jm i)).1.1 (t i).1.1 = 0 ∨
      distance (t i).1.1 (t i).1.2 < distance (t (jm i)).1.1 (t i).1.1 := by
    intro i
    rcases (hjm_ge i).lt_or_eq with h | h
    · right
      have := ht i (jm i) h
      simp only [hasHom, hjm_len] at this
      omega
    · left; rw [← h, dist_self]
  let φ : Fin k → (Σ _ : ℕ, ℕ) := fun i => ⟨distance (t i).1.1 (t i).1.2,
      if distance (t (jm i)).1.1 (t i).1.1 = 0 then 0
      else distance (t (jm i)).1.1 (t i).1.1 - distance (t i).1.1 (t i).1.2⟩
  have hmaps : ∀ i ∈ (univ : Finset (Fin k)), φ i ∈ S n := by
    intro i _
    rw [mem_S]
    have h1 := hlen i
    have h2 := dist_lt (t (jm i)).1.1 (t i).1.1
    simp only [φ]
    split_ifs <;> omega
  have hinj : Set.InjOn φ (univ : Finset (Fin k)) := by
    intro i _ i' _ h
    simp only [φ, Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨hL, ho'⟩ := h
    have hj := hjm_eq i i' hL
    rw [hj] at ho'
    have hoi := ho i
    have hoi' := ho i'
    rw [hj] at hoi
    have hoo : distance (t (jm i')).1.1 (t i).1.1 = distance (t (jm i')).1.1 (t i').1.1 := by
      split_ifs at ho' <;> omega
    have hb := dist_inj _ _ _ hoo
    apply forward_inj ht
    apply Subtype.ext
    apply Prod.ext hb
    rw [hb] at hL
    exact dist_inj _ _ _ hL
  have := card_le_card_of_injOn φ hmaps hinj
  rw [card_S n (by omega), card_univ, Fintype.card_fin] at this
  exact this

lemma key_lt {n A B L L' : ℕ} (hL : L < n) (hL' : L' < n) :
    A * n + L < B * n + L' ↔ A < B ∨ (A = B ∧ L < L') := by
  rcases lt_trichotomy A B with h | rfl | h
  · have : (A + 1) * n ≤ B * n := Nat.mul_le_mul_right n h
    rw [add_mul] at this
    constructor
    · intro; left; exact h
    · intro; omega
  · constructor
    · intro h; right; exact ⟨rfl, by omega⟩
    · rintro (h | ⟨_, h⟩) <;> omega
  · have : (B + 1) * n ≤ A * n := Nat.mul_le_mul_right n h
    rw [add_mul] at this
    constructor
    · intro; omega
    · rintro (h' | ⟨h', _⟩) <;> omega

def mk {n : ℕ} (hn : 2 ≤ n) (p : Σ _ : ℕ, ℕ) : Arc n :=
  if h : p.1 + 1 < n ∧ p.2 + p.1 < n then
    ⟨(⟨p.2, by omega⟩, ⟨p.2 + p.1, h.2⟩), by rw [dist_le _ _ (by simp)]; simp; omega⟩
  else ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by rw [dist_self]; omega⟩

lemma mk_val {n : ℕ} (hn : 2 ≤ n) (p : Σ _ : ℕ, ℕ) (hp : p ∈ S n) :
    (mk hn p).1.1.val = p.2 ∧ (mk hn p).1.2.val = p.2 + p.1 := by
  rw [mem_S] at hp
  unfold mk
  rw [dif_pos (by omega)]
  simp

end OMA.W181b

open OMA.S_arxiv_1812_00871 OMA.W181b Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_00871.main := by
  intro n hn
  classical
  refine ⟨fun m s hs => boundA hn m s hs.1, ?_⟩
  have hn2 : 2 ≤ n := by omega
  let key : (Σ _ : ℕ, ℕ) → ℕ := fun p => (2 * p.2 + p.1) * n + p.1
  have hkey : Set.InjOn key (S n : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq h
    rw [mem_coe, mem_S] at hp hq
    have h1 := (key_lt (A := 2 * p.2 + p.1) (B := 2 * q.2 + q.1) (show p.1 < n by omega)
      (show q.1 < n by omega))
    have h2 := (key_lt (A := 2 * q.2 + q.1) (B := 2 * p.2 + p.1) (show q.1 < n by omega)
      (show p.1 < n by omega))
    simp only [key] at h
    rw [h] at h1
    have e1 : ¬ (2 * p.2 + p.1 < 2 * q.2 + q.1 ∨ (2 * p.2 + p.1 = 2 * q.2 + q.1 ∧ p.1 < q.1)) :=
      fun hh => (lt_irrefl _) (h1.2 hh)
    rw [h] at h2
    have e2 : ¬ (2 * q.2 + q.1 < 2 * p.2 + p.1 ∨ (2 * q.2 + q.1 = 2 * p.2 + p.1 ∧ q.1 < p.1)) :=
      fun hh => (lt_irrefl _) (h2.2 hh)
    have hp1 : p.1 = q.1 := by omega
    have hp2 : p.2 = q.2 := by omega
    exact Sigma.ext hp1 (heq_of_eq hp2)
  let K := (S n).image key
  have hK : K.card = (n + 1).choose 2 - 1 := by
    rw [card_image_of_injOn hkey, card_S n (by omega)]
  let e := K.orderEmbOfFin hK
  have hpick : ∀ i, ∃ p ∈ S n, key p = e i := fun i => mem_image.1 (K.orderEmbOfFin_mem hK i)
  let pick : Fin ((n + 1).choose 2 - 1) → (Σ _ : ℕ, ℕ) := fun i => Classical.choose (hpick i)
  have hpS : ∀ i, pick i ∈ S n := fun i => (Classical.choose_spec (hpick i)).1
  have hpk : ∀ i, key (pick i) = e i := fun i => (Classical.choose_spec (hpick i)).2
  let s := fun i => mk hn2 (pick i)
  have hlt : ∀ i j, i < j → (2 * (pick i).2 + (pick i).1 < 2 * (pick j).2 + (pick j).1 ∨
      (2 * (pick i).2 + (pick i).1 = 2 * (pick j).2 + (pick j).1 ∧ (pick i).1 < (pick j).1)) := by
    intro i j hij
    have := e.strictMono hij
    rw [← hpk, ← hpk] at this
    have hi := hpS i; have hj := hpS j
    rw [mem_S] at hi hj
    exact (key_lt (show (pick i).1 < n by omega) (show (pick j).1 < n by omega)).1 this
  refine ⟨s, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij hh
    have h := hlt i j hij
    have hi := hpS i; have hj := hpS j
    obtain ⟨a1, a2⟩ := mk_val hn2 _ hi
    obtain ⟨b1, b2⟩ := mk_val hn2 _ hj
    rw [mem_S] at hi hj
    simp only [s, hasHom, distance, Fin.le_iff_val_le_val, a1, a2, b1, b2] at hh
    split_ifs at hh <;> omega
  · intro k t emb ht _
    exact boundA hn k t ht
  · intro x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨a1, a2⟩ := mk_val hn2 _ (hpS i)
      simp only [s, Fin.le_iff_val_le_val, a1, a2]
      omega
    · intro hx
      rw [Fin.le_iff_val_le_val] at hx
      have hx2 := x.2
      rw [dist_le _ _ hx] at hx2
      have hb := x.1.2.isLt
      let p : Σ _ : ℕ, ℕ := ⟨x.1.2.val - x.1.1.val, x.1.1.val⟩
      have hp : p ∈ S n := by rw [mem_S]; simp only [p]; omega
      have hkK : key p ∈ K := mem_image_of_mem _ hp
      have hkK' : key p ∈ Set.range e := by
        rw [range_orderEmbOfFin K hK]; exact hkK
      obtain ⟨i, hi⟩ := hkK'
      refine ⟨i, ?_⟩
      have hpi : pick i = p := hkey (hpS i) hp (by rw [hpk]; exact hi)
      obtain ⟨a1, a2⟩ := mk_val hn2 _ (hpS i)
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · show (W181b.mk hn2 (pick i)).1.1.val = _
        rw [a1, hpi]
      · show (W181b.mk hn2 (pick i)).1.2.val = _
        rw [a2, hpi]; simp only [p]; omega
  · intro i j hij
    have h := hlt i j hij
    have hi := hpS i; have hj := hpS j
    obtain ⟨a1, a2⟩ := mk_val hn2 _ hi
    obtain ⟨b1, b2⟩ := mk_val hn2 _ hj
    rw [mem_S] at hi hj
    simp only [s, diagramOrder, distance, Fin.le_iff_val_le_val, a1, a2, b1, b2]
    split_ifs <;> omega
