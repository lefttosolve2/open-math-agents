import OMAStatements.S_mo_263200
import Mathlib

namespace OMA.Sol263200

open OMA.S_mo_263200

/-- Number of characteristics of genus `g` with parity `v`. -/
def cnt (g : ℕ) (v : ZMod 2) : ℕ :=
  ∑ c : Characteristic g, (if parity c = v then 1 else 0 : ℕ)

/-- Split off the first coordinate of both binary vectors. -/
def e (g : ℕ) : (ZMod 2 × ZMod 2) × Characteristic g ≃ Characteristic (g + 1) :=
  (Equiv.prodProdProdComm (ZMod 2) (ZMod 2) (BinaryVector g) (BinaryVector g)).trans
    (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (g + 1) => ZMod 2))
      (Fin.consEquiv (fun _ : Fin (g + 1) => ZMod 2)))

lemma parity_e (g : ℕ) (x y : ZMod 2) (c : Characteristic g) :
    parity (e g ((x, y), c)) = x * y + parity c := by
  simp [parity, e, Fin.sum_univ_succ]

lemma small : ∀ p v : ZMod 2,
    (∑ x : ZMod 2, ∑ y : ZMod 2, (if x * y + p = v then 1 else 0 : ℕ)) =
      3 * (if p = v then 1 else 0 : ℕ) + (if p = v + 1 then 1 else 0 : ℕ) := by
  decide

lemma cnt_succ (g : ℕ) (v : ZMod 2) : cnt (g + 1) v = 3 * cnt g v + cnt g (v + 1) := by
  unfold cnt
  rw [← Equiv.sum_comp (e g), Fintype.sum_prod_type_right, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Fintype.sum_prod_type]
  simp only [parity_e]
  exact small _ _

lemma inv (g : ℕ) : cnt g 0 = cnt g 1 + 2 ^ g ∧ cnt g 0 + cnt g 1 = 4 ^ g := by
  induction g with
  | zero =>
    have h0 : cnt 0 0 = 1 := by simp [cnt, parity]
    have h1 : cnt 0 1 = 0 := by simp [cnt, parity]
    simp [h0, h1]
  | succ g ih =>
    obtain ⟨h1, h2⟩ := ih
    have e0 : (0 : ZMod 2) + 1 = 1 := by decide
    have e1 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [cnt_succ, cnt_succ, e0, e1, pow_succ, pow_succ]
    constructor <;> omega

lemma card_eq_cnt (g : ℕ) (v : ZMod 2) :
    Fintype.card {c : Characteristic g // parity c = v} = cnt g v := by
  rw [Fintype.card_subtype, Finset.card_filter]
  rfl

lemma card_bv (g : ℕ) : Fintype.card (BinaryVector g) = 2 ^ g := by
  simp [BinaryVector]

end OMA.Sol263200

theorem OMA.solution : type_of% @OMA.S_mo_263200.main := by
  intro g
  obtain ⟨h1, h2⟩ := OMA.Sol263200.inv g
  have h4 : (4 : ℕ) ^ g = 2 ^ g * 2 ^ g := by rw [← mul_pow]; norm_num
  constructor
  · apply Fintype.card_eq.mp
    rw [OMA.Sol263200.card_eq_cnt, Fintype.card_finset_len, Fintype.card_option,
      OMA.Sol263200.card_bv, Nat.choose_two_right, Nat.add_sub_cancel]
    symm
    apply Nat.div_eq_of_eq_mul_right (by norm_num)
    generalize (2 : ℕ) ^ g = k at h1 h4 ⊢
    generalize (4 : ℕ) ^ g = m at h2 h4
    subst h4
    rw [add_mul, one_mul]
    omega
  · apply Fintype.card_eq.mp
    rw [OMA.Sol263200.card_eq_cnt, Fintype.card_finset_len,
      OMA.Sol263200.card_bv, Nat.choose_two_right]
    symm
    apply Nat.div_eq_of_eq_mul_right (by norm_num)
    generalize (2 : ℕ) ^ g = k at h1 h4 ⊢
    generalize (4 : ℕ) ^ g = m at h2 h4
    subst h4
    rw [Nat.mul_sub_one]
    omega
