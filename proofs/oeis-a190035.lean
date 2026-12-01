import OMAStatements.S_oeis_a190035

namespace A190035Proof

open OMA.S_oeis_a190035

abbrev b := Fin 4

def o (x y z : b) : Prop :=
  y ≤ z ∧ (z = x ∨ z = y ∨ (z : ℕ) = (x : ℕ) + (y : ℕ))

instance (x y z : b) : Decidable (o x y z) := by unfold o; infer_instance

def d (x y z t : b) : Prop :=
  z ≤ t ∧ (t = x ∨ t = y ∨ t = z ∨
    (t : ℕ) = (x : ℕ) + (y : ℕ) ∨ (t : ℕ) = (x : ℕ) + (z : ℕ) ∨
    (t : ℕ) = (y : ℕ) + (z : ℕ))

instance (x y z t : b) : Decidable (d x y z t) := by unfold d; infer_instance

def F : ℕ → b → b → b → ℤ
  | 0, _, _, z => if z = 3 then 1 else 0
  | n+1, x, y, z => ∑ t : b, if d x y z t then F n y z t else 0

def e (k : ℕ) : ℤ :=
  ∑ x : b, ∑ y : b, ∑ z : b,
    if x ≤ y ∧ o x y z then F k x y z else 0

private def c {m : ℕ} (s : Fin m → b) (i : ℕ) : b :=
  if h : i < m then s ⟨i,h⟩ else 0

private theorem p {m : ℕ} (s : Fin m → b) (i : Fin m) : c s i.val = s i := by
  simp [c,i.isLt]

private theorem g {m : ℕ} (x : b) (s : Fin m → b) :
    c (Fin.cons x s) 0 = x := by simp [c]

private theorem l {m : ℕ} (x : b) (s : Fin m → b) (i : ℕ) :
    c (Fin.cons x s) (i+1) = c s i := by
  by_cases h : i < m
  · simp only [c,h, Nat.succ_lt_succ h,dite_true]
    exact Fin.cons_succ (α := fun _ => b) x s ⟨i,h⟩
  · simp [c,h,show ¬ i+1 < m+1 by omega]

private def r (f : ℕ → b) (i : ℕ) : Prop :=
  (∃ j, j < i ∧ i ≤ j+3 ∧ f i = f j) ∨
  ∃ j k, j < k ∧ k < i ∧ i ≤ j+3 ∧ (f i : ℕ) = (f j : ℕ) + (f k : ℕ)

private theorem T (f : ℕ → b) :
    o (f 0) (f 1) (f 2) ↔ f 1 ≤ f 2 ∧ r f 2 := by
  unfold o r
  apply and_congr_right; intro _
  constructor
  · rintro (h|h|h)
    · exact Or.inl ⟨0,by decide,by decide,h⟩
    · exact Or.inl ⟨1,by decide,by decide,h⟩
    · exact Or.inr ⟨0,1,by decide,by decide,by decide,h⟩
  · rintro (⟨j,E,_,h⟩|⟨j,k,E,hk,_,h⟩)
    · interval_cases j <;> tauto
    · have Z : j = 0 := by omega
      have h1 : k = 1 := by omega
      exact Or.inr (Or.inr (by simpa [Z,h1] using h))

private theorem u (f : ℕ → b) (i : ℕ) :
    d (f i) (f (i+1)) (f (i+2)) (f (i+3)) ↔ f (i+2) ≤ f (i+3) ∧ r f (i+3) := by
  unfold d r
  apply and_congr_right; intro _
  constructor
  · rintro (h|h|h|h|h|h)
    · exact Or.inl ⟨i,by omega,by omega,h⟩
    · exact Or.inl ⟨i+1,by omega,by omega,h⟩
    · exact Or.inl ⟨i+2,by omega,by omega,h⟩
    · exact Or.inr ⟨i,i+1,by omega,by omega,by omega,h⟩
    · exact Or.inr ⟨i,i+2,by omega,by omega,by omega,h⟩
    · exact Or.inr ⟨i+1,i+2,by omega,by omega,by omega,h⟩
  · rintro (⟨j,hl,hh,h⟩|⟨j,k,E,hk,hh,h⟩)
    · have R : j = i ∨ j = i+1 ∨ j = i+2 := by omega
      rcases R with rfl|rfl|rfl <;> tauto
    · have R : (j=i ∧ k=i+1) ∨ (j=i ∧ k=i+2) ∨ (j=i+1 ∧ k=i+2) := by omega
      rcases R with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto

private theorem G {m : ℕ} (s : Fin m → b) (i : Fin m) :
    r (c s) i.val ↔
    (∃ j : Fin m, j < i ∧ i.val ≤ j.val+3 ∧ s i = s j) ∨
    ∃ j k : Fin m, j < k ∧ k < i ∧ i.val ≤ j.val+3 ∧ (s i:ℕ) = (s j:ℕ)+(s k:ℕ) := by
  constructor
  · rintro (⟨j,hl,hh,h⟩|⟨j,k,E,hk,hh,h⟩)
    · have E : j < m := by omega
      exact Or.inl ⟨⟨j,hj⟩,hl,hh,by simpa [c,i.isLt,E] using h⟩
    · have a3 : j < m := by omega
      have a4 : k < m := by omega
      exact Or.inr ⟨⟨j,hj'⟩,⟨k,hk'⟩,E,hk,hh,by simpa [c,i.isLt,a3,a4] using h⟩
  · rintro (⟨j,E,hh,h⟩|⟨j,k,E,hk,hh,h⟩)
    · exact Or.inl ⟨j.val,E,hh,by simpa only [p] using h⟩
    · exact Or.inr ⟨j.val,k.val,E,hk,hh,by simpa only [p] using h⟩

private def D (k : ℕ) (f : ℕ → b) : Prop :=
  f (k+2) = 3 ∧ ∀ i < k, d (f i) (f (i+1)) (f (i+2)) (f (i+3))

private theorem H (k : ℕ) (s : Fin (k+3) → b) :
    IsArrangement (k+1) s ↔
    (c s 0 ≤ c s 1 ∧ o (c s 0) (c s 1) (c s 2)) ∧ D k (c s) := by
  let f := c s
  have S : f (k+2) = s (Fin.last (k+2)) := p s (Fin.last (k+2))
  change _ ↔ (f 0 ≤ f 1 ∧ o (f 0) (f 1) (f 2)) ∧ D k f
  rw [T]
  constructor
  · rintro ⟨hm,he,ha⟩
    have hallowed (i : ℕ) (M : i < k+3) (hmin : 2 ≤ i) : r f i :=
      (G s ⟨i,hi⟩).mpr (ha ⟨i,hi⟩ hmin)
    have P (i : ℕ) (M : i+1 < k+3) : f i ≤ f (i+1) := by
      have Z : i < k+3 := by omega
      exact (by simpa only [f,c,Z,M,dite_true] using
        (hm ⟨i,h0⟩ ⟨i+1,hi⟩ (by change i ≤ i+1; omega)))
    refine ⟨⟨hle 0 (by omega),P 1 (by omega),hallowed 2 (by omega) le_rfl⟩,S.trans he,?_⟩
    intro i M
    exact (u f i).mpr ⟨hle (i+2) (by omega),hallowed (i+3) (by omega) (by omega)⟩
  · rintro ⟨⟨h0,h1,h2⟩,he,hs⟩
    have a0 : Monotone s := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have P : f i.val ≤ f (i.val+1) := by
        rcases Nat.lt_or_ge i.val 2 with h | h
        · have M : i.val = 0 ∨ i.val = 1 := by omega
          rcases M with M|M <;> simp only [M] <;> assumption
        · obtain ⟨j,hj⟩ : ∃ j, i.val=j+2 := ⟨i.val-2,by omega⟩
          rw [E]
          exact ((u f j).mp (hs j (by omega))).1
      have a1 : f i.val = s i.castSucc := p s i.castSucc
      have a2 : f (i.val+1) = s i.succ := p s i.succ
      rw [a1,a2] at P
      exact P
    refine ⟨fun i j hij => a0 hij, S ▸ he, ?_⟩
    intro i M
    apply (G s i).mp
    by_cases heq : i.val = 2
    · rw [heq]; exact h2
    · obtain ⟨j,hj⟩ : ∃ j, i.val = j+3 := ⟨i.val-3,by omega⟩
      rw [E]
      exact ((u f j).mp (hs j (by omega))).2

private theorem U (k : ℕ) (f : ℕ → b) : D (k+1) f ↔
    d (f 0) (f 1) (f 2) (f 3) ∧ D k (fun j => f (j+1)) := by
  constructor
  · rintro ⟨hl,h⟩
    exact ⟨h 0 (by omega),hl,fun j E => h (j+1) (by omega)⟩
  · rintro ⟨h0,hl,h⟩
    refine ⟨hl,?_⟩
    rintro (_|j) E
    · exact Z
    · exact h j (by omega)

private abbrev B {k : ℕ} (x y z : b) (s : Fin k → b) : Fin (k+3) → b :=
  Fin.cons x (Fin.cons y (Fin.cons z s))

private theorem Q {k : ℕ} (x y z t : b) (s : Fin k → b) :
    D (k+1) (c (B x y z (Fin.cons t s))) ↔
    d x y z t ∧ D k (c (B y z t s)) := by
  rw [U]
  simp only [B, l, g]

private theorem q {k : ℕ} (f : (Fin (k+1) → b) → ℤ) :
    (∑ s, f s) = ∑ t : b, ∑ s : Fin k → b, f (Fin.cons t s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => b)).sum_comp f, Fintype.sum_prod_type]
  rfl

private noncomputable def J (k : ℕ) (x y z : b) : ℤ := by
  classical
  exact ∑ s : Fin k → b, if D k (c (B x y z s)) then 1 else 0

private theorem Y (k : ℕ) (x y z : b) : J k x y z = F k x y z := by
  classical
  induction k generalizing x y z with
  | zero => simp [J,D,B,l,g,F]
  | succ k ih =>
    unfold J
    rw [q]
    simp only [Q, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
    change (∑ t : b, if d x y z t then J k y z t else 0) = _
    simp only [ih,F]

theorem N (k : ℕ) : (a (k+1) : ℤ) = e k := by
  classical
  rw [a, ← Finset.sum_boole, q]
  apply Finset.sum_congr rfl
  intro x _
  rw [q]
  apply Finset.sum_congr rfl
  intro y _
  rw [q]
  apply Finset.sum_congr rfl
  intro z _
  change (∑ s : Fin k → b, if IsArrangement (k+1) (B x y z s) then (1:ℤ) else 0) = _
  simp only [H, B,l,g,ite_and,
    Finset.sum_ite_irrel,Finset.sum_const_zero]
  change (if x ≤ y then if o x y z then J k x y z else 0 else 0) = _
  rw [Y]

open PowerSeries

-- After three steps the second difference vanishes on every nondecreasing state.
private theorem K : ∀ x y z : b, x ≤ y → y ≤ z →
    F 5 x y z = 2 * F 4 x y z - F 3 x y z := by
  decide +kernel

private theorem V (k : ℕ) (x y z : b) (hxy : x ≤ y) (hyz : y ≤ z) :
    F (k+5) x y z = 2 * F (k+4) x y z - F (k+3) x y z := by
  induction k generalizing x y z with
  | zero => exact K x y z hxy hyz
  | succ k ih =>
    change (∑ t : b, if d x y z t then F (k+5) y z t else 0) =
      2 * (∑ t : b, if d x y z t then F (k+4) y z t else 0) -
        (∑ t : b, if d x y z t then F (k+3) y z t else 0)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : d x y z t
    · simpa only [if_pos h] using ih y z t hyz h.1
    · simp [h]

private theorem W (k : ℕ) :
    e (k+5) = 2 * e (k+4) - e (k+3) := by
  simp only [e, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : x ≤ y ∧ o x y z
  · simpa only [if_pos h] using V k x y z h.1 h.2.1
  · simp [h]

private theorem w :
    e 0 = 5 ∧ e 1 = 7 ∧ e 2 = 10 ∧ e 3 = 14 ∧ e 4 = 18 := by
  decide +kernel

private theorem L (k : ℕ) : e (k+2) = 4 * (k : ℤ) + 10 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 3
    · interval_cases k <;> norm_num [w.2.2.1, w.2.2.2.1, w.2.2.2.2]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k-3, by omega⟩
      rw [show j+3+2 = j+5 by omega, W,
        show j+4 = (j+2)+2 by omega, ih (j+2) (by omega),
        show j+3 = (j+1)+2 by omega, ih (j+1) (by omega)]
      push_cast
      ring

private def v (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 5 else if n = 2 then 7 else 4 * (n : ℤ) - 2

private theorem O : mk v * (1-X)^2 = X*(5-3*X+X^2+X^3) := by
  let A := mk v
  change A * _ = _
  rw [show A * (1-X)^2 = A - C 2 * (A * X^1) + A * X^2 by simp only [map_ofNat]; ring,
      show (X*(5-3*X+X^2+X^3) : PowerSeries ℤ) = C 5*X^1 - C 3*X^2 + X^3 + X^4 by
        simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C, A, coeff_mk]
  by_cases hn : n ≤ 4
  · interval_cases n <;> norm_num [v]
  · simp (disch := omega) only [v, if_pos, if_neg, Nat.cast_sub, Nat.cast_ofNat]
    ring

theorem I (ha : ∀ k : ℕ, (a (k+1) : ℤ) = e k) :
    type_of% @OMA.S_oeis_a190035.main := by
  have ht (n : ℕ) (hn : 0 < n) : (a n : ℤ) = v n := by
    by_cases hm : n ≤ 2
    · interval_cases n
      · simpa [v, w.1] using ha 0
      · simpa [v, w.2.1] using ha 1
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n-3, by omega⟩
      rw [show k+3 = (k+2)+1 by omega, ha, L]
      simp (disch := omega) only [v, if_neg, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
  constructor
  · convert O using 2
    apply congrArg mk
    funext n
    by_cases hn : n = 0
    · simp [v, hn]
    · simp [hn, ht n (by omega)]
  · intro n hn
    rw [ht n (by omega), ht (n-1) (by omega), ht (n-2) (by omega)]
    simp (disch := omega) only [v, if_neg, Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one]
    ring

end A190035Proof

open A190035Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a190035.main :=
  I N
