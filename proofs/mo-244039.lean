import OMAStatements.S_mo_244039
import Mathlib.Tactic.Ring

open OMA.S_mo_244039

namespace OMA.P_mo_244039

open Finset
variable {K : Type} [CommRing K] {p q m n r s : ℕ}

def L (A : Fin p → Fin m → K) (X : Fin m → Fin n → K) (i : Fin p) (j : Fin n) :=
  ∑ k, A i k * X k j

def R (B : Fin q → Fin n → K) (X : Fin m → Fin n → K) (i : Fin m) (j : Fin q) :=
  ∑ l, B j l * X i l

theorem comp (A : Fin p → Fin m → K) (B : Fin m → Fin r → K) (X : Fin r → Fin n → K) :
    L A (L B X) = L (fun i k => ∑ a, A i a * B a k) X := by
  funext i j
  simp only [L, mul_sum, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

theorem commute (A : Fin p → Fin m → K) (B : Fin q → Fin n → K) (X : Fin m → Fin n → K) :
    L A (R B X) = R B (L A X) := by
  funext i j
  simp only [L, R, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem addL (A : Fin p → Fin m → K) (X Y : Fin m → Fin n → K) :
    L A (X + Y) = L A X + L A Y := by
  funext i j
  simp [L, mul_add, sum_add_distrib]

theorem addR (B : Fin q → Fin n → K) (X Y : Fin m → Fin n → K) :
    R B (X + Y) = R B X + R B Y := by
  funext i j
  simp [R, mul_add, sum_add_distrib]

theorem invL (G : Fin m → Fin m → K)
    (hg : ∀ i k, (∑ a, G i a * G a k) = if i = k then 1 else 0)
    (X : Fin m → Fin n → K) : L G (L G X) = X := by
  rw [comp]
  funext i j
  simp [L, hg, ite_mul]

theorem adjL (A : Fin m → Fin m → K) (ha : ∀ i k, A i k = A k i)
    (X Y : Fin m → Fin n → K) : innerProd (L A X) Y = innerProd X (L A Y) := by
  simp only [innerProd, L, mul_sum, sum_mul]
  calc
    (∑ i, ∑ j, ∑ k, A i k * X k j * Y i j) =
        ∑ i, ∑ k, ∑ j, A i k * X k j * Y i j := by
          exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, A i k * X k j * Y i j := sum_comm
    _ = ∑ k, ∑ j, ∑ i, X k j * (A k i * Y i j) := by
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [ha i k]; ring

theorem adjR (B : Fin n → Fin n → K) (hb : ∀ j l, B j l = B l j)
    (X Y : Fin m → Fin n → K) : innerProd (R B X) Y = innerProd X (R B Y) := by
  simp only [innerProd, R, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by rw [hb j l]; ring

theorem ipAdd (X Y Z : Fin m → Fin n → K) :
    innerProd X (Y + Z) = innerProd X Y + innerProd X Z := by
  simp [innerProd, mul_add, sum_add_distrib]

theorem rcomp (A : Fin p → Fin q → K) (B : Fin q → Fin n → K) (X : Fin m → Fin n → K) :
    R A (R B X) = R (fun j l => ∑ b, A j b * B b l) X := by
  funext i j
  exact congrFun (congrFun (comp A B (fun l k => X k l)) j) i

theorem fact (u : Fin r → Fin m → K) (v : Fin s → Fin n → K) (C : Fin r → Fin s → K) :
    tensorBasisMap u v C = L (fun i a => u a i) (R (fun j b => v b j) C) := by
  funext i j
  simp only [tensorBasisMap, L, R, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem linj (u : Fin r → Fin m → K)
    (hi : ∀ c : Fin r → K, (∀ i, (∑ a, c a * u a i) = 0) → c = 0) :
    Function.Injective (L (n := n) (fun i a => u a i)) := by
  intro X Y h
  funext a j
  have e (i : Fin m) := congrFun (congrFun h i) j
  have z := hi (fun b => X b j - Y b j) (fun i => by
    simp only [sub_mul, sum_sub_distrib]
    simpa only [L, mul_comm] using sub_eq_zero.mpr (e i))
  exact sub_eq_zero.mp (congrFun z a)

theorem basisKernel (A G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (ker : ∀ X, prodDirac A G B X = 0 ↔ L A X = 0 ∧ R B X = 0)
    (u : Fin r → Fin m → K) (v : Fin s → Fin n → K)
    (huk : ∀ a, applyMat A (u a) = 0)
    (hui : ∀ c : Fin r → K, (∀ i, (∑ a, c a * u a i) = 0) → c = 0)
    (hus : ∀ w, applyMat A w = 0 → ∃ c : Fin r → K, ∀ i, w i = ∑ a, c a * u a i)
    (hvk : ∀ b, applyMat B (v b) = 0)
    (hvi : ∀ d : Fin s → K, (∀ j, (∑ b, d b * v b j) = 0) → d = 0)
    (hvs : ∀ z, applyMat B z = 0 → ∃ d : Fin s → K, ∀ j, z j = ∑ b, d b * v b j) :
    (∀ C, prodDirac A G B (tensorBasisMap u v C) = 0) ∧
    (∀ C₁ C₂, tensorBasisMap u v C₁ = tensorBasisMap u v C₂ → C₁ = C₂) ∧
    (∀ X, prodDirac A G B X = 0 → ∃ C, tensorBasisMap u v C = X) := by
  have leftZero : (fun i a => ∑ k, A i k * u a k) = 0 := by
    funext i a
    exact congrFun (huk a) i
  have rightZero : (fun j b => ∑ l, B j l * v b l) = 0 := by
    funext j b
    exact congrFun (hvk b) j
  refine ⟨fun C => (ker _).2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [fact, comp, leftZero]
    funext i j
    simp [L]
  · rw [fact, ← commute, rcomp, rightZero]
    funext i j
    simp [L, R]
  · intro C₁ C₂ e
    simp only [fact] at e
    have he := linj u hui e
    have ht : L (fun j b => v b j) (fun b a => C₁ a b) =
        L (fun j b => v b j) (fun b a => C₂ a b) := by
      funext j a
      exact congrFun (congrFun he a) j
    have hc := linj v hvi ht
    funext a b
    exact congrFun (congrFun hc b) a
  · intro X hx
    obtain ⟨hl, hr⟩ := (ker X).1 hx
    have hcol (j : Fin n) : applyMat A (fun i => X i j) = 0 := by
      funext i
      exact congrFun (congrFun hl i) j
    choose c hc using fun j => hus _ (hcol j)
    let Y := fun a j => c j a
    have hy : L (fun i a => u a i) Y = X := by
      funext i j
      simpa only [L, Y, mul_comm] using (hc j i).symm
    have hry : R B Y = 0 := by
      apply linj u hui
      rw [commute, hy, hr]
      funext i j
      simp [L]
    have hrow (a : Fin r) : applyMat B (Y a) = 0 := by
      funext j
      exact congrFun (congrFun hry a) j
    choose d hd using fun a => hvs _ (hrow a)
    refine ⟨d, ?_⟩
    have eqY : R (fun j b => v b j) d = Y := by
      funext a j
      simpa only [R, mul_comm] using (hd a j).symm
    rw [fact, eqY, hy]

theorem grade (G : Fin m → Fin m → K) (H : Fin n → Fin n → K)
    (u : Fin r → Fin m → K) (v : Fin s → Fin n → K) (e : Fin r → K) (f : Fin s → K)
    (hu : ∀ a i, applyMat G (u a) i = e a * u a i)
    (hv : ∀ b j, applyMat H (v b) j = f b * v b j) (C : Fin r → Fin s → K) :
    L G (R H (tensorBasisMap u v C)) =
      tensorBasisMap u v (fun a b => (e a * f b) * C a b) := by
  rw [fact u v C, ← commute, comp, rcomp, fact]
  have hU (i : Fin m) (a : Fin r) : (∑ k, G i k * u a k) = e a * u a i := hu a i
  have hV (j : Fin n) (b : Fin s) : (∑ l, H j l * v b l) = f b * v b j := hv b j
  funext i j
  simp only [L, R, hU, hV, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem sq_nonneg (X : Fin m → Fin n → K) : 0 ≤ innerProd X X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

theorem sq_zero (X : Fin m → Fin n → K) (h : innerProd X X = 0) : X = 0 := by
  funext i j
  have hi := (sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ (univ : Finset (Fin m))) =>
    sum_nonneg fun l (_ : l ∈ (univ : Finset (Fin n))) => mul_self_nonneg (X k l))).mp h i (mem_univ i)
  have hj := (sum_eq_zero_iff_of_nonneg (fun l (_ : l ∈ (univ : Finset (Fin n))) =>
    mul_self_nonneg (X i l))).mp hi j (mem_univ j)
  exact (mul_eq_zero.mp hj).elim id id

theorem core (A G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (ha : ∀ i k, A i k = A k i) (hb : ∀ j l, B j l = B l j)
    (hg : ∀ i k, G i k = G k i)
    (hgg : ∀ i k, (∑ a, G i a * G a k) = if i = k then 1 else 0)
    (hag : ∀ i k, (∑ a, A i a * G a k) + (∑ a, G i a * A a k) = 0) :
    let D := fun X : Fin m → Fin n → K => L A X + L G (R B X)
    (∀ X, D (D X) = L A (L A X) + R B (R B X)) ∧
    (∀ X, innerProd (D X) (D X) = innerProd (L A X) (L A X) + innerProd (R B X) (R B X)) ∧
    (∀ X, D X = 0 ↔ L A X = 0 ∧ R B X = 0) := by
  let D := fun X : Fin m → Fin n → K => L A X + L G (R B X)
  change (∀ X, D (D X) = _) ∧ (∀ X, innerProd (D X) (D X) = _) ∧ (∀ X, D X = 0 ↔ _)
  have cross (Y : Fin m → Fin n → K) : L A (L G Y) + L G (L A Y) = 0 := by
    rw [comp, comp]
    funext i j
    change (∑ k, (∑ a, A i a * G a k) * Y k j) + (∑ k, (∑ a, G i a * A a k) * Y k j) = 0
    simp only [← sum_add_distrib, ← add_mul, hag, zero_mul, sum_const_zero]
  have lap X : D (D X) = L A (L A X) + R B (R B X) := by
    dsimp [D]
    rw [addL, addR, addL, ← commute A B, ← commute G B, invL G hgg]
    rw [← add_assoc, add_assoc (L A (L A X)), cross, add_zero]
  have adj X Y : innerProd (D X) Y = innerProd X (D Y) := by
    change (∑ i, ∑ j, (L A X i j + L G (R B X) i j) * Y i j) = innerProd X (D Y)
    simp only [add_mul, sum_add_distrib]
    change innerProd (L A X) Y + innerProd (L G (R B X)) Y = innerProd X (L A Y + L G (R B Y))
    rw [adjL A ha, adjL G hg, adjR B hb, commute G B, ipAdd]
  have norm X : innerProd (D X) (D X) = innerProd (L A X) (L A X) + innerProd (R B X) (R B X) := by
    rw [adj, lap, ipAdd, ← adjL A ha, ← adjR B hb]
  refine ⟨lap, norm, fun X => ⟨?_, ?_⟩⟩
  · intro h
    have e := norm X
    rw [h] at e
    have es : innerProd (L A X) (L A X) + innerProd (R B X) (R B X) = 0 := by
      simpa [innerProd] using e.symm
    have hleft := (le_add_of_nonneg_right (sq_nonneg (R B X)) :
      innerProd (L A X) (L A X) ≤ _)
    have hright := (le_add_of_nonneg_left (sq_nonneg (L A X)) :
      innerProd (R B X) (R B X) ≤ _)
    rw [es] at hleft hright
    exact ⟨sq_zero _ (le_antisymm hleft (sq_nonneg _)),
      sq_zero _ (le_antisymm hright (sq_nonneg _))⟩
  · rintro ⟨hl, hr⟩
    change L A X + L G (R B X) = 0
    rw [hl, hr, zero_add]
    funext i j
    simp [L]

theorem contrast (A G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (hg : ∀ i k, (∑ a, G i a * G a k) = if i = k then 1 else 0)
    (u : Fin m → K) (v : Fin n → K)
    (hu : applyMat A u = 0) (hu' : u ≠ 0) (hv : applyMat B v ≠ 0) :
    L A (R B (fun i j => u i * v j)) = 0 ∧
    prodDirac A G B (fun i j => u i * v j) ≠ 0 := by
  have rank (M : Fin m → Fin m → K) (w : Fin n → K) :
      L M (fun i j => u i * w j) = fun i j => applyMat M u i * w j := by
    funext i j
    simp only [L, applyMat, sum_mul, mul_assoc]
  have rr : R B (fun i j => u i * v j) = fun i j => u i * applyMat B v j := by
    funext i j
    simp only [R, applyMat, mul_sum, mul_left_comm]
  refine ⟨?_, ?_⟩
  · rw [rr, rank, hu]
    simp [Pi.zero_def]
  · intro hd
    change L A (fun i j => u i * v j) + L G (R B (fun i j => u i * v j)) = 0 at hd
    rw [rank, hu] at hd
    have hz : L G (R B (fun i j => u i * v j)) = 0 := by
      have e : (fun (i : Fin m) (j : Fin n) => (0 : Fin m → K) i * v j) = 0 := by
        funext i j
        simp
      rwa [e, zero_add] at hd
    have hr := invL G hg (R B (fun i j => u i * v j))
    rw [hz, rr] at hr
    have hp (i : Fin m) (j : Fin n) : u i * applyMat B v j = 0 := by
      simpa [L, Pi.zero_def] using (congrFun (congrFun hr i) j).symm
    apply hv
    funext j
    by_contra hj
    apply hu'
    funext i
    exact (mul_eq_zero.mp (hp i j)).resolve_right hj

end OMA.P_mo_244039

open OMA.P_mo_244039

theorem OMA.solution : type_of% @OMA.S_mo_244039.main := by
  refine ⟨?_, ?_, by intros; ring, ?_, ?_⟩
  · intro K _ _ _ m n A G B ha hb hg hgg hag
    exact core A G B ha hb hg hgg hag
  · intro K _ _ _ m n r s A G B H ha hb hg hgg hag u v e f huk hui hus hvk hvi hvs hug hvg
    obtain ⟨h₁, h₂, h₃⟩ :=
      basisKernel A G B (core A G B ha hb hg hgg hag).2.2 u v huk hui hus hvk hvi hvs
    exact ⟨h₁, h₂, h₃, grade G H u v e f hug hvg⟩
  · intro K _ _ _ m n A G B hg u v hu hu' hv
    exact contrast A G B hg u v hu hu' hv
  · intro K _ _ _ B₁ B₂ m n r s A G B ha hb hg hgg hag u v huk hui hus hvk hvi hvs x y
    exact basisKernel (A x) (G x) (B y)
      (core (A x) (G x) (B y) (ha x) (hb y) (hg x) (hgg x) (hag x)).2.2
      (u x) (v y) (huk x) (hui x) (hus x) (hvk y) (hvi y) (hvs y)
