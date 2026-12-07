import OMAStatements.S_mo_467051

open scoped BigOperators
open Finset

namespace OMA.S_mo_467051

noncomputable section

private abbrev Word (n : ℕ) := Fin n → Fin 256

private def diffSites {n : ℕ} (a b : Word n) : Finset (Fin n) :=
  univ.filter fun i ↦ a i ≠ b i

private def position {n : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ n / 2) :
    (↥s) ↪ Fin (n / 2) :=
  (Function.Embedding.nonempty_of_card_le (by simpa using hs)).some

private def pack {n : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ n / 2) (a : Word n) :
    Fin (n / 2) → Fin 256 := by
  classical
  exact fun j ↦ if he : ∃ i : ↥s, position s hs i = j then a he.choose.1 else 0

private lemma pack_at {n : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ n / 2)
    (a : Word n) (i : ↥s) : pack s hs a (position s hs i) = a i.1 := by
  unfold pack
  have he : ∃ j : ↥s, position s hs j = position s hs i := ⟨i, rfl⟩
  rw [dif_pos he]
  exact congrArg (fun j : ↥s ↦ a j.1) ((position s hs).injective he.choose_spec)

private lemma pack_congr {n : ℕ} {s t : Finset (Fin n)} (eq : s = t)
    (hs : s.card ≤ n / 2) (ht : t.card ≤ n / 2) (w : Word n) :
    pack s hs w = pack t ht w := by
  subst t
  rfl

private lemma dense_collision {n : ℕ} (hn : 0 < n) (f : Word n → Fin n → Fin 4) :
    ∃ a b, f a = f b ∧ n / 2 < (diffSites a b).card := by
  classical
  by_contra! h
  have hrep : ∀ q : Fin n → Fin 4, ∃ b : Word n, (∃ a, f a = q) → f b = q := by
    intro q
    by_cases he : ∃ a, f a = q
    · obtain ⟨b, hb⟩ := he
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨fun _ ↦ 0, fun hh ↦ (he hh).elim⟩
  choose rep hre using hrep
  let d (a : Word n) := diffSites a (rep (f a))
  have hd (a : Word n) : (d a).card ≤ n / 2 := h a _ (hre _ ⟨a, rfl⟩).symm
  let encode (a : Word n) :
      (Fin n → Fin 4) × Finset (Fin n) × (Fin (n / 2) → Fin 256) :=
    ⟨f a, d a, pack (d a) (hd a) a⟩
  have inj : Function.Injective encode := by
    intro a b eq
    have ef : f a = f b := congrArg Prod.fst eq
    have es : d a = d b := congrArg (fun z ↦ z.2.1) eq
    have ep : pack (d a) (hd a) a = pack (d b) (hd b) b := congrArg (fun z ↦ z.2.2) eq
    funext i
    by_cases hi : i ∈ d a
    · have epack : pack (d a) (hd a) a = pack (d a) (hd a) b :=
        ep.trans (pack_congr es (hd a) (hd b) b).symm
      exact (pack_at (d a) (hd a) a ⟨i,hi⟩).symm.trans
        ((congrFun epack _).trans (pack_at (d a) (hd a) b ⟨i,hi⟩))
    · have ha : a i = rep (f a) i := by
        simpa [d, diffSites] using hi
      have hb : b i = rep (f b) i := by
        simpa [d, diffSites] using (show i ∉ d b by rwa [← es])
      exact ha.trans ((congrArg (fun q ↦ rep q i) ef).trans hb.symm)
  have hc := Fintype.card_le_of_injective _ inj
  simp only [Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_finset] at hc
  have hc' : (2 : ℕ) ^ (8 * n) ≤ 2 ^ (2 * n + (n + 8 * (n / 2))) := by
    simpa only [pow_add, pow_mul, show (2 : ℕ)^8 = 256 by decide,
      show (2 : ℕ)^2 = 4 by decide] using hc
  have he : 8 * n ≤ 2 * n + (n + 8 * (n / 2)) := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).1 hc'
  omega

private def box {p : ℕ} [NeZero p] (a : ZMod p) : Fin 4 :=
  ⟨a.val / (p / 4 + 1), by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p / 4 + 1)).2
    have := ZMod.val_lt a
    omega⟩

private lemma quarter_of_integer_lift {p : ℕ} [NeZero p] {a : ZMod p} (z : ℤ)
    (hz : (z : ZMod p) = a) (hb : 4 * z.natAbs ≤ p) : QuarterLift a := by
  have hp : 0 < (p : ℤ) := by exact_mod_cast NeZero.pos p
  have hb' : 4 * (z.natAbs : ℤ) ≤ (p : ℤ) := by exact_mod_cast hb
  have hm : z * 2 ∈ Set.Ioc (-(p : ℤ)) p := by
    rw [Set.mem_Ioc]
    rcases z.natAbs_eq with h | h <;> omega
  have he := (ZMod.valMinAbs_spec a z).2 ⟨hz.symm, hm⟩
  simpa only [QuarterLift, he] using hb

private lemma quarter_of_same_box {p : ℕ} [NeZero p] {a b : ZMod p}
    (h : box a = box b) : QuarterLift (a - b) := by
  refine quarter_of_integer_lift ((a.val : ℤ) - b.val) ?_ ?_
  · simp
  · have he := congrArg Fin.val h
    change a.val / (p / 4 + 1) = b.val / (p / 4 + 1) at he
    have hvalA := Nat.mod_add_div a.val (p / 4 + 1)
    have hvalB := Nat.mod_add_div b.val (p / 4 + 1)
    have ha := Nat.mod_lt a.val (by omega : 0 < p / 4 + 1)
    have hb := Nat.mod_lt b.val (by omega : 0 < p / 4 + 1)
    rw [he] at hvalA
    rcases le_total a.val b.val with hle | hle
    · rw [Int.natAbs_natCast_sub_natCast_of_le hle]
      omega
    · rw [← Int.natAbs_neg, neg_sub, Int.natAbs_natCast_sub_natCast_of_le hle]
      omega

private lemma transform_sub {p n : ℕ} (ζ : ZMod p) (a b : Fin n → ℤ) (k : ℕ) :
    transform ζ (fun i ↦ a i - b i) k = transform ζ a k - transform ζ b k := by
  simp only [transform, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private lemma dense_small {p n : ℕ} [NeZero p] (hn : 0 < n) (ζ : ZMod p) :
    ∃ y : Fin n → ℤ, (∀ i, (y i).natAbs ≤ 255) ∧ n / 2 < (support y).card ∧
      ∀ j : Fin n, QuarterLift (transform ζ y (2 * j.val + 1)) := by
  let f (a : Word n) (j : Fin n) := box (transform ζ (fun i ↦ (a i).val) (2 * j.val + 1))
  obtain ⟨a, b, h, hd⟩ := dense_collision hn f
  refine ⟨fun i ↦ (a i).val - (b i).val, ?_, ?_, ?_⟩
  · intro i
    exact Int.natAbs_coe_sub_coe_le_of_le (by have := (a i).isLt; omega)
      (by have := (b i).isLt; omega)
  · convert hd using 2
    ext i
    simp only [support, diffSites, mem_filter, mem_univ, true_and, ne_eq]
    rw [sub_eq_zero, Int.natCast_inj]
    exact not_congr Fin.ext_iff.symm
  · intro j
    rw [transform_sub]
    exact quarter_of_same_box (congrFun h j)

private lemma unit_exponent {n : ℕ} (hn : 0 < n) (k : (ZMod (2 * n))ˣ) :
    ∃ j : Fin n, (k : ZMod (2 * n)).val = 2 * j.val + 1 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hc := (ZMod.val_coe_unit_coprime k).of_dvd_right (show 2 ∣ 2 * n from dvd_mul_right _ _)
  obtain ⟨j, hj⟩ := hc.odd_of_right
  have ht := ZMod.val_lt (k : ZMod (2 * n))
  exact ⟨⟨j, by omega⟩, by omega⟩

private lemma odd_has_unit (d : ℕ) (j : Fin (2 ^ d)) :
    ∃ k : (ZMod (2 * 2 ^ d))ˣ, (k : ZMod (2 * 2 ^ d)).val = 2 * j.val + 1 := by
  have : NeZero (2 * 2 ^ d) := ⟨by positivity⟩
  have ho : Odd (2 * j.val + 1) := ⟨j.val, rfl⟩
  have hc : (2 * j.val + 1).Coprime (2 * 2 ^ d) := by
    rw [← pow_succ']
    exact (ho.coprime_two_right).pow_right _
  refine ⟨ZMod.unitOfCoprime _ hc, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt]
  omega

private lemma nonzero_transform {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (ζ : ZMod p) (hz : IsPrimitiveRoot ζ (2 * n)) (y : Fin n → ℤ)
    (hy : ∃ i, (y i : ZMod p) ≠ 0) :
    ∃ j : Fin n, transform ζ y (2 * j.val + 1) ≠ 0 := by
  classical
  let F : Polynomial (ZMod p) := ∑ i : Fin n, Polynomial.monomial i.val (y i : ZMod p)
  have hd : F.natDegree ≤ n - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_monomial_le _).trans (by have := i.isLt; omega)
  have he (j : Fin n) : F.eval (ζ ^ (2 * j.val + 1)) = transform ζ y (2 * j.val + 1) := by
    unfold F transform
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, ← pow_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.mul_comm (2 * j.val + 1)]
  by_contra! hh
  have hinj : Function.Injective (fun j : Fin n ↦ ζ ^ (2 * j.val + 1)) := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have eq := hz.pow_inj (i := 2 * i.val + 1) (j := 2 * j.val + 1)
      (by omega) (by omega) h
    exact Fin.ext (by omega)
  have hzF := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hinj
    (fun j ↦ (he j).trans (hh j)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨i, hi⟩ := hy
  have hc : F.coeff i.val = (y i : ZMod p) := by
    simp only [F, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · exact Polynomial.coeff_monomial_same _ _
    · intro j _ hji
      exact Polynomial.coeff_monomial_of_ne (y j : ZMod p) (fun eq ↦ hji (Fin.ext eq.symm))
    · simp
  rw [hzF, Polynomial.coeff_zero] at hc
  exact hi hc.symm

private lemma primitive_exists {p n : ℕ} [Fact p.Prime] (hp : 257 ≤ p)
    (hdvd : 2 * n ∣ p - 1) : ∃ ζ : ZMod p, IsPrimitiveRoot ζ (2 * n) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hu
  have ho : orderOf u ≠ 0 := by omega
  have hdiv : 2 * n ∣ orderOf u := hu ▸ hdvd
  exact ⟨((u ^ (orderOf u / (2 * n))) : (ZMod p)ˣ),
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2
      (orderOf_pow_orderOf_div ho hdiv))⟩

theorem result :
    ∀ (p d : ℕ), p.Prime → 257 ≤ p → 2 * 2 ^ d ∣ p - 1 →
    (∃ ζ : ZMod p, IsPrimitiveRoot ζ (2 * 2 ^ d)) ∧
    ∀ ζ : ZMod p, IsPrimitiveRoot ζ (2 * 2 ^ d) →
      ∃ y : Fin (2 ^ d) → ℤ,
        (∀ i, (y i).natAbs ≤ 255) ∧ 2 ^ d / 2 < (support y).card ∧
        (∀ k : (ZMod (2 * 2 ^ d))ˣ, QuarterLift (transform ζ y (k : ZMod (2 * 2 ^ d)).val)) ∧
        (∃ k : (ZMod (2 * 2 ^ d))ˣ, transform ζ y (k : ZMod (2 * 2 ^ d)).val ≠ 0) := by
  intro p d hp hlarge hdvd
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨primitive_exists hlarge hdvd, ?_⟩
  intro ζ hz
  have hn : 0 < 2 ^ d := by positivity
  obtain ⟨y, hy, hs, hh⟩ := dense_small hn ζ
  refine ⟨y, hy, hs, ?_, ?_⟩
  · intro k
    obtain ⟨j, hj⟩ := unit_exponent hn k
    rw [hj]
    exact hh j
  · obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < (support y).card)
    have hyi : y i ≠ 0 := (Finset.mem_filter.1 hi).2
    have hcast : (y i : ZMod p) ≠ 0 := by
      intro hz'
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz'
      have hle := Int.natAbs_le_of_dvd_ne_zero hd hyi
      rw [Int.natAbs_natCast] at hle
      have := hy i
      omega
    obtain ⟨j, hj⟩ := nonzero_transform hn ζ hz y ⟨i, hcast⟩
    obtain ⟨k, hk⟩ := odd_has_unit d j
    exact ⟨k, by simpa only [hk] using hj⟩

end
end OMA.S_mo_467051

theorem OMA.solution : type_of% @OMA.S_mo_467051.main := OMA.S_mo_467051.result
