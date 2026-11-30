import OMAStatements.S_mo_234529

open FirstOrder Filter OMA.S_mo_234529

namespace MO234529Proof

-- Action of ZMod 3 on ZMod 2 × ZMod 2 with no fixed points on nonzero elements
def rot3 (c : ZMod 3) (p : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if c = 0 then p else if c = 1 then (p.2, p.1 + p.2) else (p.1 + p.2, p.1)

lemma rot3_zero (p : ZMod 2 × ZMod 2) : rot3 0 p = p := by
  revert p; decide

lemma rot3_add (c1 c2 : ZMod 3) (p : ZMod 2 × ZMod 2) :
    rot3 (c1 + c2) p = rot3 c1 (rot3 c2 p) := by
  revert c1 c2 p; decide

lemma rot3_add_vec (c : ZMod 3) (p q : ZMod 2 × ZMod 2) :
    rot3 c (p + q) = rot3 c p + rot3 c q := by
  revert c p q; decide

lemma rot3_zero_vec (c : ZMod 3) : rot3 c 0 = 0 := by
  revert c; decide

lemma rot3_surj_add (c : ZMod 3) (hc : c ≠ 0) (p : ZMod 2 × ZMod 2) :
    ∃ q : ZMod 2 × ZMod 2, q + rot3 c q = p := by
  revert c hc p; decide

lemma vec2_add_self (p : ZMod 2 × ZMod 2) : p + p = 0 := by
  revert p; decide

abbrev H (n : ℕ) := Fin n → ZMod 3
abbrev X (n : ℕ) := {χ : Fin n → ZMod 3 // χ ≠ 0}
abbrev V (n : ℕ) := X n → (ZMod 2 × ZMod 2)

def dot {n : ℕ} (χ : Fin n → ZMod 3) (h : H n) : ZMod 3 :=
  ∑ i : Fin n, χ i * h i

lemma dot_zero {n : ℕ} (χ : Fin n → ZMod 3) : dot χ 0 = 0 := by
  simp [dot]

lemma dot_add {n : ℕ} (χ : Fin n → ZMod 3) (h1 h2 : H n) :
    dot χ (h1 + h2) = dot χ h1 + dot χ h2 := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_neg {n : ℕ} (χ : Fin n → ZMod 3) (h : H n) :
    dot χ (-h) = -dot χ h := by
  simp [dot, Finset.sum_neg_distrib]

def actH {n : ℕ} (h : H n) (v : V n) : V n :=
  fun χ => rot3 (dot χ.1 h) (v χ)

lemma actH_zero {n : ℕ} (v : V n) : actH 0 v = v := by
  funext χ; simp [actH, dot_zero, rot3_zero]

lemma actH_add {n : ℕ} (h1 h2 : H n) (v : V n) : actH (h1 + h2) v = actH h1 (actH h2 v) := by
  funext χ; simp [actH, dot_add, rot3_add]

lemma actH_add_vec {n : ℕ} (h : H n) (v1 v2 : V n) : actH h (v1 + v2) = actH h v1 + actH h v2 := by
  funext χ; simp [actH, rot3_add_vec]

lemma actH_zero_vec {n : ℕ} (h : H n) : actH h 0 = 0 := by
  funext χ; simp [actH, rot3_zero_vec]

lemma V_add_self {n : ℕ} (v : V n) : v + v = 0 := by
  funext χ; exact vec2_add_self (v χ)

-- Semidirect product G n = V n ⋊ H n
structure G (n : ℕ) where
  v : V n
  h : H n

lemma G.ext {n : ℕ} {a b : G n} (hv : a.v = b.v) (hh : a.h = b.h) : a = b := by
  cases a; cases b; congr

instance (n : ℕ) : One (G n) := ⟨⟨0, 0⟩⟩
instance (n : ℕ) : Mul (G n) := ⟨fun a b => ⟨a.v + actH a.h b.v, a.h + b.h⟩⟩
instance (n : ℕ) : Inv (G n) := ⟨fun a => ⟨actH (-a.h) a.v, -a.h⟩⟩

instance (n : ℕ) : Group (G n) where
  mul_assoc a b c := by
    apply G.ext
    · show a.v + actH a.h b.v + actH (a.h + b.h) c.v =
        a.v + actH a.h (b.v + actH b.h c.v)
      rw [actH_add, actH_add_vec, add_assoc]
    · exact add_assoc a.h b.h c.h
  one_mul a := by
    apply G.ext
    · show 0 + actH 0 a.v = a.v
      rw [zero_add, actH_zero]
    · exact zero_add a.h
  mul_one a := by
    apply G.ext
    · show a.v + actH a.h 0 = a.v
      rw [actH_zero_vec, add_zero]
    · exact add_zero a.h
  inv_mul_cancel a := by
    apply G.ext
    · show actH (-a.h) a.v + actH (-a.h) a.v = 0
      exact V_add_self _
    · exact neg_add_cancel a.h

-- Every hom G n →* Multiplicative (ZMod 2) is trivial!
lemma hom_G_eq_one {n : ℕ} (f : G n →* Multiplicative (ZMod 2)) (g : G n) : f g = 1 := by
  have hsq : ∀ y : Multiplicative (ZMod 2), y ^ 2 = 1 := by
    intro y
    rw [sq]
    change Multiplicative.ofAdd (Multiplicative.toAdd y + Multiplicative.toAdd y) = Multiplicative.ofAdd 0
    congr 1
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    exact h2 _
  have hf_sq : ∀ a : G n, f (a ^ 2) = 1 := fun a => by rw [map_pow]; exact hsq _
  -- Step 1: f ⟨0, h⟩ = 1 because ⟨0, h⟩^3 = 1
  have hfH : ∀ h : H n, f ⟨0, h⟩ = 1 := by
    intro h
    have h3 : (⟨0, h⟩ : G n) ^ 3 = 1 := by
      have hpow : (⟨0, h⟩ : G n) ^ 3 = ⟨0, h + h + h⟩ := by
        rw [pow_succ, pow_succ, pow_one]
        apply G.ext
        · change 0 + actH h 0 + actH (h + h) 0 = 0
          simp [actH_zero_vec]
        · rfl
      rw [hpow]
      apply G.ext
      · rfl
      · funext i
        have h3z : ∀ z : ZMod 3, z + z + z = 0 := by decide
        exact h3z (h i)
    have hf3 : f ⟨0, h⟩ ^ 3 = 1 := by rw [← map_pow, h3, map_one]
    have hf2 : f ⟨0, h⟩ ^ 2 = 1 := hsq _
    calc f ⟨0, h⟩ = f ⟨0, h⟩ ^ 2 * f ⟨0, h⟩ := by rw [hf2, one_mul]
      _ = f ⟨0, h⟩ ^ 3 := (pow_succ (f ⟨0, h⟩) 2).symm
      _ = 1 := hf3
  -- Step 2: f ⟨single χ p, 0⟩ = 1 for every χ : X n and p : ZMod 2 × ZMod 2
  let singleV (χ : X n) (p : ZMod 2 × ZMod 2) : V n :=
    fun χ' => if χ' = χ then p else 0
  have hfSingle : ∀ (χ : X n) (p : ZMod 2 × ZMod 2), f ⟨singleV χ p, 0⟩ = 1 := by
    intro χ p
    have hex : ∃ i : Fin n, χ.1 i ≠ 0 := by
      by_contra h0
      push_neg at h0
      exact χ.2 (funext h0)
    obtain ⟨i0, hi0⟩ := hex
    let h0 : H n := fun j => if j = i0 then 1 else 0
    have hdot : dot χ.1 h0 = χ.1 i0 := by
      unfold dot
      rw [Finset.sum_eq_single i0]
      · simp [h0]
      · intro j _ hj; simp [h0, hj]
      · intro hnot; exact absurd (Finset.mem_univ i0) hnot
    obtain ⟨q, hq⟩ := rot3_surj_add (dot χ.1 h0) (by rwa [hdot]) p
    have hsq_eq : (⟨singleV χ q, h0⟩ : G n) ^ 2 = ⟨singleV χ p, 0⟩ * ⟨0, h0 + h0⟩ := by
      rw [sq]
      apply G.ext
      · funext χ'
        change singleV χ q χ' + rot3 (dot χ'.1 h0) (singleV χ q χ') =
          singleV χ p χ' + rot3 (dot χ'.1 0) 0
        rw [rot3_zero_vec, add_zero]
        by_cases hχ : χ' = χ
        · subst hχ; simp [singleV, hq]
        · simp [singleV, hχ, rot3_zero_vec]
      · change h0 + h0 = 0 + (h0 + h0)
        rw [zero_add]
    have h1 : f ((⟨singleV χ q, h0⟩ : G n) ^ 2) = 1 := hf_sq _
    rw [hsq_eq, map_mul, hfH, mul_one] at h1
    exact h1
  -- Step 3: Decompose any v : V n as a finite product over X n
  have hfV : ∀ v : V n, f ⟨v, 0⟩ = 1 := by
    intro v
    have hprod : ∀ s : Finset (X n),
        f ⟨fun χ => if χ ∈ s then v χ else 0, 0⟩ = 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        have hzero : (⟨fun χ => if χ ∈ (∅ : Finset (X n)) then v χ else 0, 0⟩ : G n) = 1 := by
          apply G.ext
          · funext χ; simp; rfl
          · rfl
        rw [hzero, map_one]
      | cons a s ha ih =>
        have hmul : (⟨fun χ => if χ ∈ Finset.cons a s ha then v χ else 0, 0⟩ : G n) =
            ⟨singleV a (v a), 0⟩ * ⟨fun χ => if χ ∈ s then v χ else 0, 0⟩ := by
          apply G.ext
          · funext χ
            change (if χ ∈ Finset.cons a s ha then v χ else 0) =
              singleV a (v a) χ + actH 0 (fun χ' => if χ' ∈ s then v χ' else 0) χ
            rw [actH_zero]
            by_cases hxa : χ = a
            · subst hxa; simp [singleV, ha]
            · simp [singleV, hxa, Finset.mem_cons]
          · change (0 : H n) = 0 + 0; simp
        rw [hmul, map_mul, hfSingle, ih, one_mul]
    have huniv := hprod Finset.univ
    convert huniv using 2
    apply G.ext
    · funext χ; simp
    · rfl
  have hsplit : g = ⟨g.v, 0⟩ * ⟨0, g.h⟩ := by
    apply G.ext
    · change g.v = g.v + actH 0 0
      rw [actH_zero, add_zero]
    · change g.h = 0 + g.h
      rw [zero_add]
  rw [hsplit, map_mul, hfV, hfH, one_mul]

-- Special element xElem n cannot be written as a product of k < n squares!
def xElem (n : ℕ) : G n := ⟨fun _ => (1, 0), 0⟩

lemma xElem_ne_prod_squares {n k : ℕ} (hkn : k < n) (gs : Fin k → G n) :
    xElem n ≠ (List.ofFn (fun j : Fin k => (gs j) ^ 2)).prod := by
  -- Pigeonhole on T : (Fin n → ZMod 3) → (Fin k → ZMod 3)
  let T : (Fin n → ZMod 3) → (Fin k → ZMod 3) := fun χ j => dot χ (gs j).h
  have hcard : Fintype.card (Fin k → ZMod 3) < Fintype.card (Fin n → ZMod 3) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_lt_pow_right (by norm_num) hkn
  obtain ⟨χ1, χ2, hne, hTeq⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard
  let χ0 : X n := ⟨χ1 - χ2, sub_ne_zero.mpr hne⟩
  have hχ0 : ∀ j : Fin k, dot χ0.1 (gs j).h = 0 := by
    intro j
    have h1 : ∑ i : Fin n, χ1 i * (gs j).h i = ∑ i : Fin n, χ2 i * (gs j).h i := congrFun hTeq j
    dsimp only [χ0, dot]
    have hsub : ∑ i : Fin n, (χ1 - χ2) i * (gs j).h i =
        (∑ i : Fin n, χ1 i * (gs j).h i) - (∑ i : Fin n, χ2 i * (gs j).h i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sub_mul]
    rw [hsub, h1, sub_self]
  -- Every element in the list has (.v χ0 = 0 ∧ dot χ0.1 .h = 0), preserved by product
  have hprod_prop : ∀ l : List (G n),
      (∀ a ∈ l, a.v χ0 = 0 ∧ dot χ0.1 a.h = 0) →
      l.prod.v χ0 = 0 ∧ dot χ0.1 l.prod.h = 0 := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, dot_zero _⟩
    | cons a t ih =>
      intro hall
      have ha := hall a (List.mem_cons_self ..)
      have ht := ih (fun b hb => hall b (List.mem_cons_of_mem a hb))
      rw [List.prod_cons]
      constructor
      · change a.v χ0 + rot3 (dot χ0.1 a.h) (t.prod.v χ0) = 0
        rw [ha.1, ha.2, rot3_zero, ht.1, add_zero]
      · change dot χ0.1 (a.h + t.prod.h) = 0
        rw [dot_add, ha.2, ht.2, add_zero]
  have hsq_prop : ∀ a ∈ List.ofFn (fun j : Fin k => (gs j) ^ 2),
      a.v χ0 = 0 ∧ dot χ0.1 a.h = 0 := by
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    rw [sq]
    constructor
    · change (gs j).v χ0 + rot3 (dot χ0.1 (gs j).h) ((gs j).v χ0) = 0
      rw [hχ0 j, rot3_zero]
      exact vec2_add_self _
    · change dot χ0.1 ((gs j).h + (gs j).h) = 0
      rw [dot_add, hχ0 j, add_zero]
  intro heq
  have hv0 := (hprod_prop _ hsq_prop).1
  rw [← heq] at hv0
  have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) := by decide
  exact h10 hv0

-- Ultraproduct group structure & Łoś bridge
section UltraproductGroup

universe v

abbrev M (n : ℕ) : Type v := ULift.{v} (G n)

noncomputable def ℱ : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite

lemma ℱ_le_cofinite : (ℱ : Filter ℕ) ≤ Filter.cofinite :=
  Ultrafilter.of_le Filter.cofinite

abbrev U : Type v := (ℱ : Filter ℕ).Product (M.{v})

noncomputable instance : One U := ⟨Quotient.mk _ (fun _ => 1)⟩

noncomputable instance : Mul U :=
  ⟨Quotient.lift₂ (fun a b => Quotient.mk _ (fun n => a n * b n)) (fun a1 b1 a2 b2 ha hb => by
    apply Quotient.sound
    exact Filter.mem_of_superset (Filter.inter_mem ha hb) fun n ⟨h1, h2⟩ => by
      change a1 n * b1 n = a2 n * b2 n
      rw [h1, h2])⟩

noncomputable instance : Inv U :=
  ⟨Quotient.lift (fun a => Quotient.mk _ (fun n => (a n)⁻¹)) (fun a1 a2 ha => by
    apply Quotient.sound
    exact Filter.mem_of_superset ha fun n h => by
      change (a1 n)⁻¹ = (a2 n)⁻¹
      rw [h])⟩

noncomputable instance : Group U where
  mul_assoc a b c := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    induction c using Quotient.ind with | _ c =>
    apply Quotient.sound
    exact Filter.Eventually.of_forall fun n => mul_assoc (a n) (b n) (c n)
  one_mul a := by
    induction a using Quotient.ind with | _ a =>
    apply Quotient.sound
    exact Filter.Eventually.of_forall fun n => one_mul (a n)
  mul_one a := by
    induction a using Quotient.ind with | _ a =>
    apply Quotient.sound
    exact Filter.Eventually.of_forall fun n => mul_one (a n)
  inv_mul_cancel a := by
    induction a using Quotient.ind with | _ a =>
    apply Quotient.sound
    exact Filter.Eventually.of_forall fun n => inv_mul_cancel (a n)

noncomputable def mkU (f : ∀ n : ℕ, M.{v} n) : U.{v} := Quotient.mk _ f

lemma U_prod_list (l : List (∀ n : ℕ, M.{v} n)) :
    (l.map mkU).prod = mkU (fun n => (l.map (fun f => f n)).prod) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rfl

lemma mkU_sq (f : ∀ n : ℕ, M.{v} n) : (mkU f) ^ 2 = mkU (fun n => (f n) ^ 2) := by
  rw [sq]
  change Quotient.mk _ (fun n => f n * f n) = Quotient.mk _ (fun n => f n ^ 2)
  congr 1; funext n; exact (sq (f n)).symm

-- The groupLanguage structure `interpret U` equals Mathlib's `Ultraproduct.structure`!
lemma interpret_U_eq_ultraproduct :
    letI : ∀ n : ℕ, groupLanguage.Structure (M.{v} n) := fun n => interpret (M.{v} n)
    interpret (U.{v}) = FirstOrder.Language.Ultraproduct.structure := by
  letI : ∀ n : ℕ, groupLanguage.Structure (M.{v} n) := fun n => interpret (M.{v} n)
  refine FirstOrder.Language.Structure.ext ?_ ?_
  · funext m f x
    cases f with
    | one =>
      have hcast := FirstOrder.Language.Ultraproduct.funMap_cast (L := groupLanguage) (u := ℱ)
        (M := fun n => M.{v} n) (GroupOp.one : groupLanguage.Functions 0) (fun i _ => Fin.elim0 i)
      have hx2 : x = fun i : Fin 0 => ((fun _ => Fin.elim0 i : ∀ n, M.{v} n) : U.{v}) := by
        funext i; exact Fin.elim0 i
      rw [hx2]
      exact hcast.symm
    | inv =>
      have h0 := Quotient.out_eq (x 0)
      have hx : x = fun i : Fin 1 => ((fun _ => Quotient.out (x 0)) i : U.{v}) := by
        funext i; fin_cases i; exact h0.symm
      have hcast := FirstOrder.Language.Ultraproduct.funMap_cast (L := groupLanguage) (u := ℱ)
        (M := fun n => M.{v} n) (GroupOp.inv : groupLanguage.Functions 1) (fun _ => Quotient.out (x 0))
      rw [hx]
      exact hcast.symm
    | mul =>
      have h0 := Quotient.out_eq (x 0)
      have h1 := Quotient.out_eq (x 1)
      let y : Fin 2 → ∀ n, M.{v} n := ![Quotient.out (x 0), Quotient.out (x 1)]
      have hx : x = fun i : Fin 2 => (y i : U.{v}) := by
        funext i; fin_cases i
        · exact h0.symm
        · exact h1.symm
      have hcast := FirstOrder.Language.Ultraproduct.funMap_cast (L := groupLanguage) (u := ℱ)
        (M := fun n => M.{v} n) (GroupOp.mul : groupLanguage.Functions 2) y
      rw [hx]
      exact hcast.symm
  · funext m r; exact nomatch r

-- Element xStar in U is NOT in the subgroup generated by squares!
noncomputable def xStar : U.{v} := Quotient.mk _ (fun n => ULift.up (xElem n))

lemma xStar_notMem_sqSubgroup :
    xStar.{v} ∉ Subgroup.closure {y : U.{v} | ∃ g : U.{v}, y = g ^ 2} := by
  -- Characterize Subgroup.closure {squares} as products of lists of squares
  let S : Subgroup (U.{v}) :=
    { carrier := {y | ∃ l : List (U.{v}), y = (l.map (fun g => g ^ 2)).prod}
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro a b ⟨la, rfl⟩ ⟨lb, rfl⟩
        exact ⟨la ++ lb, by rw [List.map_append, List.prod_append]⟩
      inv_mem' := by
        rintro a ⟨l, rfl⟩
        refine ⟨l.reverse.map (fun g => g⁻¹), ?_⟩
        induction l with
        | nil => simp
        | cons g t ih =>
          simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
            List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one, ← ih]
          congr 1
          rw [sq, sq, mul_inv_rev] }
  have hle : Subgroup.closure {y : U.{v} | ∃ g : U.{v}, y = g ^ 2} ≤ S := by
    rw [Subgroup.closure_le]
    rintro y ⟨g, rfl⟩
    exact ⟨[g], by simp⟩
  intro hmem
  obtain ⟨l, hl⟩ := hle hmem
  -- Lift l to representatives in ∀ n, M n
  let k := l.length
  let rep : Fin k → ∀ n : ℕ, M.{v} n := fun j => Quotient.out (l.get j)
  have hl_eq : l = (List.ofFn rep).map mkU := by
    refine List.ext_get (by simp [k]) fun i hi1 hi2 => ?_
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, rep, mkU]
    exact (Quotient.out_eq (l.get ⟨i, hi1⟩)).symm
  have hprod_eq : (l.map (fun g => g ^ 2)).prod =
      mkU (fun n => (List.ofFn (fun j : Fin k => (rep j n) ^ 2)).prod) := by
    rw [hl_eq, List.map_map]
    have hfn : ((fun g : U.{v} => g ^ 2) ∘ mkU) = mkU ∘ (fun f : ∀ n : ℕ, M.{v} n => fun n => (f n) ^ 2) := by
      funext f; exact mkU_sq f
    rw [hfn, ← List.map_map, U_prod_list]
    congr 1; funext n
    simp only [List.map_map, List.map_ofFn]
    rfl
  rw [hprod_eq] at hl
  have hev1 : {n : ℕ | ULift.up (xElem n) = (List.ofFn (fun j : Fin k => (rep j n) ^ 2)).prod} ∈ (ℱ : Filter ℕ) :=
    Quotient.exact hl
  have hev2 : {n : ℕ | k < n} ∈ (ℱ : Filter ℕ) := by
    apply ℱ_le_cofinite
    rw [Filter.mem_cofinite]
    refine (Set.finite_le_nat k).subset ?_
    intro n hn
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hn
    exact hn
  have hne := (ℱ : Filter ℕ).nonempty_of_mem (Filter.inter_mem hev1 hev2)
  obtain ⟨n, hn1, hn2⟩ := hne
  have hdown : xElem n = (List.ofFn (fun j : Fin k => ((rep j n).down) ^ 2)).prod := by
    have := congrArg ULift.down hn1
    simpa [List.map_ofFn] using this.trans (by
      clear hn1
      have hmap : ∀ (m : ℕ) (f : Fin m → M.{v} n),
          (List.ofFn f).prod.down = (List.ofFn (fun j => (f j).down)).prod := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro f
          rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
          exact congrArg ((f 0).down * ·) (ih _)
      exact hmap k (fun j => (rep j n) ^ 2))
  exact xElem_ne_prod_squares hn2 (fun j => (rep j n).down) hdown

-- Since xStar ∉ K (normal subgroup of squares), U surjects onto Multiplicative (ZMod 2)!
lemma exists_surj_U : ∃ f : U.{v} →* Multiplicative (ZMod 2), Function.Surjective f := by
  set K : Subgroup (U.{v}) := Subgroup.closure {y : U.{v} | ∃ g : U.{v}, y = g ^ 2}
  haveI hKnorm : K.Normal := by
    constructor
    intro a ha g
    -- Conjugate of K lies in K because conjugate of a square is a square
    have hconj : K ≤ K.comap (MulAut.conj g).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      show g * x ^ 2 * g⁻¹ ∈ K
      have heq : g * x ^ 2 * g⁻¹ = (g * x * g⁻¹) ^ 2 := by
        symm
        calc (g * x * g⁻¹) ^ 2 = (g * x * g⁻¹) * (g * x * g⁻¹) := sq _
          _ = g * x * (g⁻¹ * g) * x * g⁻¹ := by simp only [mul_assoc]
          _ = g * (x * x) * g⁻¹ := by rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
          _ = g * x ^ 2 * g⁻¹ := by rw [← sq]
      rw [heq]
      exact Subgroup.subset_closure ⟨g * x * g⁻¹, rfl⟩
    exact hconj ha
  set A := U.{v} ⧸ K
  have hsq1 : ∀ a : A, a * a = 1 := by
    intro a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    rw [← sq]
    exact Subgroup.subset_closure ⟨g, rfl⟩
  have hinv_eq : ∀ a : A, a⁻¹ = a := fun a => by
    have := hsq1 a
    exact inv_eq_of_mul_eq_one_right this
  have hcomm : ∀ a b : A, a * b = b * a := fun a b => by
    calc a * b = (a * b)⁻¹ := (hinv_eq _).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv_eq, hinv_eq]
  letI : CommGroup A := { (inferInstance : Group A) with mul_comm := hcomm }
  -- Additive A is a ZMod 2 vector space!
  let smul2 : ZMod 2 → Additive A → Additive A := fun c x => if c.val = 0 then 0 else x
  letI : Module (ZMod 2) (Additive A) :=
    { smul := smul2
      one_smul := fun x => rfl
      mul_smul := fun c d x => by
        change smul2 (c * d) x = smul2 c (smul2 d x)
        fin_cases c <;> fin_cases d <;> rfl
      smul_zero := fun c => by
        change smul2 c 0 = 0
        fin_cases c <;> rfl
      smul_add := fun c x y => by
        change smul2 c (x + y) = smul2 c x + smul2 c y
        fin_cases c
        · exact (zero_add (0 : Additive A)).symm
        · rfl
      add_smul := fun c d x => by
        change smul2 (c + d) x = smul2 c x + smul2 d x
        fin_cases c <;> fin_cases d
        · exact (zero_add (0 : Additive A)).symm
        · exact (zero_add x).symm
        · exact (add_zero x).symm
        · exact (show x + x = 0 from hsq1 (Additive.toMul x)).symm
      zero_smul := fun x => rfl }
  let q : Additive A := Additive.ofMul (QuotientGroup.mk xStar.{v})
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 : (QuotientGroup.mk xStar.{v} : A) = 1 := h0
    rw [QuotientGroup.eq_one_iff] at h1
    exact xStar_notMem_sqSubgroup h1
  let B := Module.Basis.ofVectorSpace (ZMod 2) (Additive A)
  have hrepr_ne : B.repr q ≠ 0 := by
    intro h0
    exact hq_ne (B.repr.injective (by simpa using h0))
  have hex_i : ∃ i, B.repr q i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hrepr_ne (Finsupp.ext h)
  obtain ⟨i0, hi0⟩ := hex_i
  let L : Additive A →ₗ[ZMod 2] ZMod 2 := (Finsupp.lapply i0).comp B.repr.toLinearMap
  have hLq1 : L q = 1 := by
    have hne : L q ≠ 0 := hi0
    have hval : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact hval _ hne
  let φA : A →* Multiplicative (ZMod 2) :=
    { toFun := fun a => Multiplicative.ofAdd (L (Additive.ofMul a))
      map_one' := by simp [map_zero]
      map_mul' := fun a b => by
        change Multiplicative.ofAdd (L (Additive.ofMul a + Additive.ofMul b)) = _
        rw [map_add]
        rfl }
  refine ⟨φA.comp (QuotientGroup.mk' K), ?_⟩
  intro y
  have hy : y = 1 ∨ y = Multiplicative.ofAdd (1 : ZMod 2) := by
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h2 (Multiplicative.toAdd y) with h0 | h1
    · left; exact Multiplicative.toAdd.injective (by simpa using h0)
    · right; exact Multiplicative.toAdd.injective (by simpa using h1)
  rcases hy with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨xStar.{v}, ?_⟩
    show Multiplicative.ofAdd (L q) = Multiplicative.ofAdd 1
    rw [hLq1]

end UltraproductGroup

end MO234529Proof

theorem OMA.solution : type_of% @OMA.S_mo_234529.main := by
  intro hall
  obtain ⟨φ, hφ⟩ := hall (ULift (Multiplicative (ZMod 2)))
  letI : ∀ n : ℕ, OMA.S_mo_234529.groupLanguage.Structure (MO234529Proof.M n) :=
    fun n => OMA.S_mo_234529.interpret (MO234529Proof.M n)
  -- Show U models φ via surjection onto ULift (Multiplicative (ZMod 2))
  have hU_surj : ∃ f : MO234529Proof.U →* ULift (Multiplicative (ZMod 2)), Function.Surjective f := by
    obtain ⟨f0, hf0⟩ := MO234529Proof.exists_surj_U
    let upHom : Multiplicative (ZMod 2) →* ULift (Multiplicative (ZMod 2)) :=
      { toFun := ULift.up
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨upHom.comp f0, ?_⟩
    rintro ⟨y⟩
    obtain ⟨x, hx⟩ := hf0 y
    exact ⟨x, by simp [upHom, hx]⟩
  have hU_sat_interp :
      letI : OMA.S_mo_234529.groupLanguage.Structure MO234529Proof.U :=
        OMA.S_mo_234529.interpret MO234529Proof.U
      FirstOrder.Language.BoundedFormula.Realize φ (isEmptyElim : Empty → MO234529Proof.U)
        (Fin.elim0 : Fin 0 → MO234529Proof.U) :=
    (hφ MO234529Proof.U).mpr hU_surj
  have hU_sat_ultra : MO234529Proof.U ⊨ φ := by
    change @FirstOrder.Language.Sentence.Realize _ _ FirstOrder.Language.Ultraproduct.structure φ
    rw [← MO234529Proof.interpret_U_eq_ultraproduct]
    exact hU_sat_interp
  rw [FirstOrder.Language.Ultraproduct.sentence_realize] at hU_sat_ultra
  obtain ⟨n, hn⟩ := (MO234529Proof.ℱ : Filter ℕ).nonempty_of_mem hU_sat_ultra
  have hn_surj : ∃ f : MO234529Proof.M n →* ULift (Multiplicative (ZMod 2)), Function.Surjective f :=
    (hφ (MO234529Proof.M n)).mp hn
  obtain ⟨f, hf⟩ := hn_surj
  let fG : MO234529Proof.G n →* Multiplicative (ZMod 2) :=
    { toFun := fun g => (f (ULift.up g)).down
      map_one' := by
        change (f 1).down = 1
        rw [map_one]; rfl
      map_mul' := fun a b => by
        change (f (ULift.up a * ULift.up b)).down = _
        rw [map_mul]; rfl }
  obtain ⟨⟨g⟩, hg⟩ := hf (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)))
  have h1 : fG g = 1 := MO234529Proof.hom_G_eq_one fG g
  have h2 : fG g = Multiplicative.ofAdd (1 : ZMod 2) := congrArg ULift.down hg
  rw [h1] at h2
  have h01 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd h2
  exact absurd h01 (by decide)
