import OMAStatements.S_mo_434028
import Mathlib

/-!
Base `β = -1 + i` with digits `0, 1`. `V s = [0 ∈ s] + β · V (s shifted down)`, and `β` divides
`a + bi` exactly when `a + b` is even, so the parity of `re + im` reads off the last digit;
cancelling `β` gives uniqueness digit by digit. Existence: `z = d + β w` with `d ∈ {0,1}` and
`2 N(w) = N(z - d) < 2 N(z)` except for `0, -1, ±i, -2 ± i`, which are written out directly.
-/


abbrev β434 : GaussianInt := ⟨-1, 1⟩

noncomputable def V434 (s : Finset ℕ) : GaussianInt := ∑ n ∈ s, β434 ^ n

/-- shift down -/
def sh (s : Finset ℕ) : Finset ℕ := (s.filter (fun n => ¬ n = 0)).image (fun n => n - 1)

private lemma V_split (s : Finset ℕ) : V434 s = (if 0 ∈ s then 1 else 0) + β434 * V434 (sh s) := by
  classical
  have hs : s = (s.filter (fun n => n = 0)) ∪ (s.filter (fun n => ¬ n = 0)) :=
    (Finset.filter_union_filter_not_eq (p := fun n => n = 0) s).symm
  have hdisj : Disjoint (s.filter (fun n => n = 0)) (s.filter (fun n => ¬ n = 0)) :=
    Finset.disjoint_filter_filter_not s s _
  unfold V434
  conv_lhs => rw [hs, Finset.sum_union hdisj]
  congr 1
  · by_cases h0 : 0 ∈ s
    · rw [if_pos h0, show s.filter (fun n => n = 0) = {0} by ext n; simp; rintro rfl; exact h0]
      simp
    · rw [if_neg h0, show s.filter (fun n => n = 0) = ∅ by ext n; simp; rintro h rfl; exact h0 h]
      simp
  · unfold sh
    rw [Finset.sum_image (by intro a ha b hb h; simp at ha hb; simp at h; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp at hn
    rw [← pow_succ']; congr 1; omega

private lemma par (s : Finset ℕ) : ((V434 s).re + (V434 s).im) % 2 = if 0 ∈ s then 1 else 0 := by
  rw [V_split]
  set w := V434 (sh s)
  split_ifs <;> simp <;> omega

private lemma mem_sh (s : Finset ℕ) (n : ℕ) : n ∈ sh s ↔ n + 1 ∈ s := by
  unfold sh; simp; constructor
  · rintro ⟨a, ⟨ha, hpos⟩, rfl⟩; rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)]
  · intro h; exact ⟨n + 1, ⟨h, by omega⟩, by omega⟩

private lemma uniq : ∀ n : ℕ, ∀ s t : Finset ℕ, V434 s = V434 t → (n ∈ s ↔ n ∈ t) := by
  intro n
  induction n with
  | zero =>
    intro s t h
    have := par s; rw [h, par t] at this
    by_cases hs : 0 ∈ s <;> by_cases ht : 0 ∈ t <;> simp [hs, ht] at this ⊢
  | succ n ih =>
    intro s t h
    have h0 : (0 ∈ s ↔ 0 ∈ t) := by
      have := par s; rw [h, par t] at this
      by_cases hs : 0 ∈ s <;> by_cases ht : 0 ∈ t <;> simp [hs, ht] at this ⊢
    have e := h
    rw [V_split s, V_split t] at e
    have e2 : β434 * V434 (sh s) = β434 * V434 (sh t) := by
      by_cases hs : 0 ∈ s
      · rw [if_pos hs, if_pos (h0.1 hs)] at e; exact add_left_cancel e
      · rw [if_neg hs, if_neg (fun ht => hs (h0.2 ht))] at e; exact add_left_cancel e
    have e3 : V434 (sh s) = V434 (sh t) := mul_left_cancel₀ (by decide) e2
    rw [← mem_sh, ← mem_sh]; exact ih _ _ e3

private lemma lift_rep (s' : Finset ℕ) (b : Bool) :
    V434 ((if b then {0} else ∅) ∪ s'.image (· + 1)) = (if b then 1 else 0) + β434 * V434 s' := by
  rw [V_split]
  have h1 : (0 ∈ (if b then {0} else ∅) ∪ s'.image (· + 1)) ↔ b = true := by
    cases b <;> simp
  have h2 : sh ((if b then {0} else ∅) ∪ s'.image (· + 1)) = s' := by
    ext n; rw [mem_sh]; cases b <;> simp
  rw [h2]
  by_cases hb : b = true
  · rw [if_pos (h1.2 hb), if_pos hb]
  · rw [if_neg (fun h => hb (h1.1 h)), if_neg hb]

private lemma ex : ∀ m : ℕ, ∀ z : GaussianInt, (z.re ^ 2 + z.im ^ 2).toNat = m → ∃ s, V434 s = z := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro z hz
    obtain ⟨a, b⟩ := z
    simp only at hz
    by_cases h00 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h00; exact ⟨∅, by simp [V434]; rfl⟩
    by_cases hex : (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨ (a = -2 ∧ b = 1) ∨
        (a = -2 ∧ b = -1)
    · rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨{0, 2, 3, 4}, by decide⟩
      · exact ⟨{0, 1}, by decide⟩
      · exact ⟨{0, 1, 2}, by decide⟩
      · exact ⟨{0, 1, 2, 3, 4}, by decide⟩
      · exact ⟨{0, 1, 3, 5, 6, 7}, by decide⟩
    set dd : ℤ := (a + b) % 2 with hdd
    have hd01 : dd = 0 ∨ dd = 1 := by omega
    set a' := a - dd
    set x := (b - a') / 2 with hx
    set y := -(a' + b) / 2 with hy
    have hx2 : 2 * x = b - a' := by omega
    have hy2 : 2 * y = -(a' + b) := by omega
    have hzw : (⟨a, b⟩ : GaussianInt) = dd + β434 * ⟨x, y⟩ := by
      ext <;> simp <;> omega
    have hnorm : 2 * (x ^ 2 + y ^ 2) = a' ^ 2 + b ^ 2 := by
      have : (2 * x) ^ 2 + (2 * y) ^ 2 = 2 * (a' ^ 2 + b ^ 2) := by rw [hx2, hy2]; ring
      linarith
    have hlt : x ^ 2 + y ^ 2 < a ^ 2 + b ^ 2 := by
      rcases hd01 with h0 | h1
      · have : a' = a := by simp [a', h0]
        rw [this] at hnorm
        have : 0 < a ^ 2 + b ^ 2 := by
          by_contra hc; push Not at hc
          apply h00; constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
        nlinarith
      · have : a' = a - 1 := by simp [a', h1]
        rw [this] at hnorm
        by_contra hc; push Not at hc
        have hb1 : b ^ 2 ≤ 2 := by nlinarith [sq_nonneg (a + 1)]
        have ha1 : (a + 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg b]
        have hb' : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
        have ha' : -2 ≤ a ∧ a ≤ 0 := by constructor <;> nlinarith
        obtain ⟨hb1', hb2'⟩ := hb'
        obtain ⟨ha1', ha2'⟩ := ha'
        interval_cases a <;> interval_cases b <;> simp_all <;> omega
    have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_lt (by positivity) hlt
    obtain ⟨s', hs'⟩ := ih (x ^ 2 + y ^ 2).toNat (by rw [← hz]; exact (Int.toNat_lt_toNat hpos).2 hlt) ⟨x, y⟩ rfl
    refine ⟨(if dd = 1 then {0} else ∅) ∪ s'.image (· + 1), ?_⟩
    have := lift_rep s' (decide (dd = 1))
    simp only [decide_eq_true_eq] at this
    rw [this, hs', hzw]
    congr 1
    rcases hd01 with h | h <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_434028.main := by
  intro z
  obtain ⟨s, hs⟩ := ex _ z rfl
  refine ⟨s, hs, fun t ht => ?_⟩
  ext n
  exact (uniq n t s (ht.trans hs.symm))
