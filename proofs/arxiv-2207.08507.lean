import OMAStatements.S_arxiv_2207_08507
import Mathlib


theorem OMA.endPow {α : Type} (g : Function.End α) (n : ℕ) :
    g ^ n = (g^[n] : Function.End α) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ih]
    exact (Function.iterate_succ' (show α → α from g) k).symm

theorem OMA.key {F : Type} [DecidableEq F] (f : F → F)
    (S : Finset F) (hmem : ∀ x ∈ S, f x ∈ S) (p : ℕ) [Fact p.Prime]
    (hp : ∀ x : F, f^[p] x = x) (hfix : ∀ x y, f x = x → f y = y → x = y) :
    ∃ k ≤ 1, S.card ≡ k [MOD p] := by
  let g : Function.End S := fun x : S => ⟨f x, hmem x x.2⟩
  have hit : ∀ n (x : S), ((g^[n]) x).val = f^[n] x.val := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
  have hg : g ^ p ^ 1 = 1 := by
    rw [pow_one, OMA.endPow]
    funext x
    apply Subtype.ext
    exact (hit p x).trans (hp x)
  have := Equiv.Perm.card_fixedPoints_modEq hg
  rw [Fintype.card_coe] at this
  refine ⟨_, ?_, this⟩
  rw [Fintype.card_le_one_iff_subsingleton]
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hfix _ _ (congrArg Subtype.val hx) (congrArg Subtype.val hy)

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08507.main := by
  intro F _ _ _ hF a b ha0 hsq hne S hS himg
  have hmem : ∀ x ∈ S, (fun x => a * x + b) x ∈ S := by
    intro x hx
    have := Finset.mem_image_of_mem (fun x => a * x + b) hx
    rwa [himg] at this
  by_cases ha1 : a = 1
  · subst ha1
    have hb : b ≠ 0 := by tauto
    have h3 : (3 : F) = 0 := by
      have h27 := FiniteField.cast_card_eq_zero F
      rw [hF] at h27
      have : (3 : F) ^ 3 = 0 := by rw [← h27]; norm_num
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have hp : ∀ x : F, (fun x => 1 * x + b)^[3] x = x := by
      intro x
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
      linear_combination b * h3
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨k, hk, hmod⟩ := OMA.key _ S hmem 3 hp (by
      intro x y hx hy
      exfalso; apply hb; simpa using hx)
    rw [hS] at hmod
    unfold Nat.ModEq at hmod; omega
  · have h13 : a ^ 13 = 1 := by
      obtain ⟨c, rfl⟩ := hsq
      have hc : c ≠ 0 := by rintro rfl; simp at ha0
      have := FiniteField.pow_card_sub_one_eq_one c hc
      rw [hF] at this
      rw [← this]; ring
    have hsub : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    set c := b / (1 - a) with hc
    have h1a : (1 - a) ≠ 0 := fun h => hsub (by linear_combination -h)
    have hcb : b = c * (1 - a) := by rw [hc]; field_simp
    have hform : ∀ n x, (fun x => a * x + b)^[n] x = c + a ^ n * (x - c) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ k ih => intro x; rw [Function.iterate_succ_apply', ih, hcb]; ring
    have hp : ∀ x : F, (fun x => a * x + b)^[13] x = x := by
      intro x; rw [hform, h13]; ring
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    obtain ⟨k, hk, hmod⟩ := OMA.key _ S hmem 13 hp (by
      intro x y hx hy
      have hx' : a * x + b = x := hx
      have ex : (a - 1) * (x - c) = 0 := by linear_combination hx' - hcb
      have hy' : a * y + b = y := hy
      have ey : (a - 1) * (y - c) = 0 := by linear_combination hy' - hcb
      have := (mul_eq_zero.mp ex).resolve_left hsub
      have := (mul_eq_zero.mp ey).resolve_left hsub
      linear_combination ‹x - c = 0› - ‹y - c = 0›)
    rw [hS] at hmod
    unfold Nat.ModEq at hmod; omega
