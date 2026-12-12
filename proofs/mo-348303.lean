import OMAStatements.S_mo_348303

namespace OMA.P_mo_348303

open OMA.S_mo_348303

private theorem finSumInt_congr :
    ∀ {n : Nat} {f g : Fin n → Int},
      (∀ i, f i = g i) → finSumInt f = finSumInt g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSumInt]
    rw [finSumInt_congr (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSumInt_eq_zero :
    ∀ {n : Nat} {f : Fin n → Int},
      (∀ i, f i = 0) → finSumInt f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
    simp only [finSumInt]
    rw [finSumInt_eq_zero (fun i => h i.castSucc), h (Fin.last n), Int.add_zero]

private theorem finSumInt_add :
    ∀ {n : Nat} (f g : Fin n → Int),
      finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [finSumInt]
    rw [finSumInt_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSumInt_mul_left :
    ∀ {n : Nat} (c : Int) (f : Fin n → Int),
      c * finSumInt f = finSumInt (fun i => c * f i)
  | 0, _, _ => Int.mul_zero _
  | n + 1, c, f => by
    simp only [finSumInt, Int.mul_add]
    rw [finSumInt_mul_left c (fun i => f i.castSucc)]

private theorem finSumInt_mul_right :
    ∀ {n : Nat} (f : Fin n → Int) (c : Int),
      finSumInt f * c = finSumInt (fun i => f i * c)
  | 0, _, _ => Int.zero_mul _
  | n + 1, f, c => by
    simp only [finSumInt, Int.add_mul]
    rw [finSumInt_mul_right (fun i => f i.castSucc) c]

private theorem finSumInt_swap :
    ∀ {m n : Nat} (f : Fin m → Fin n → Int),
      finSumInt (fun i => finSumInt (fun j => f i j)) =
      finSumInt (fun j => finSumInt (fun i => f i j))
  | 0, _, _ => by
    simp only [finSumInt]
    exact (finSumInt_eq_zero (fun _ => rfl)).symm
  | m + 1, n, f => by
    simp only [finSumInt]
    rw [finSumInt_swap (fun i j => f i.castSucc j), ← finSumInt_add]

private theorem finSumInt_nonneg :
    ∀ {n : Nat} {f : Fin n → Int},
      (∀ i, 0 ≤ f i) → 0 ≤ finSumInt f
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, h => by
    simp only [finSumInt]
    have h1 := finSumInt_nonneg (fun i : Fin n => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

private theorem finSumInt_pos_of_mem :
    ∀ {n : Nat} {f : Fin n → Int},
      (∀ i, 0 ≤ f i) → (∃ i, 0 < f i) → 0 < finSumInt f
  | 0, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, hnn, ⟨i, hi⟩ => by
    simp only [finSumInt]
    have h1 := finSumInt_nonneg (fun j : Fin n => hnn j.castSucc)
    have h2 := hnn (Fin.last n)
    by_cases hlast : i = Fin.last n
    · subst hlast; omega
    · have hlt : i.val < n := by have := i.isLt; have hne : i.val ≠ n := fun h => hlast (Fin.ext h); omega
      have hcast : (⟨i.val, hlt⟩ : Fin n).castSucc = i := Fin.ext rfl
      have hp := finSumInt_pos_of_mem (fun k : Fin n => hnn k.castSucc) ⟨⟨i.val, hlt⟩, by rw [hcast]; exact hi⟩
      omega

private theorem finSumInt_single :
    ∀ {n : Nat} (i₀ : Fin n) (v : Int),
      finSumInt (fun i : Fin n => if i = i₀ then v else 0) = v
  | 0, i₀, _ => Fin.elim0 i₀
  | n + 1, i₀, v => by
    simp only [finSumInt]
    by_cases hlast : i₀ = Fin.last n
    · subst hlast
      have hz : finSumInt (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 :=
        finSumInt_eq_zero (fun i => by
          rw [if_neg (fun heq => by
            have := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at this
            omega)])
      rw [hz, if_pos rfl, Int.zero_add]
    · have hlt : i₀.val < n := by have := i₀.isLt; have hne : i₀.val ≠ n := fun h => hlast (Fin.ext h); omega
      let j : Fin n := ⟨i₀.val, hlt⟩
      have hj : i₀ = j.castSucc := Fin.ext rfl
      rw [hj]
      have h1 : finSumInt (fun i : Fin n => if i.castSucc = j.castSucc then v else 0) =
          finSumInt (fun i : Fin n => if i = j then v else 0) := by
        apply finSumInt_congr; intro i
        by_cases h : i = j
        · subst h; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg (fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))), if_neg h]
      have hne : Fin.last n ≠ j.castSucc := fun heq => by
        have := congrArg Fin.val heq
        simp only [Fin.val_last, Fin.val_castSucc] at this
        omega
      rw [h1, finSumInt_single j v, if_neg hne, Int.add_zero]

private theorem fin_exists_ne_zero :
    ∀ {r : Nat} (f : Fin r → Int), f ≠ (fun _ => 0) → ∃ i : Fin r, f i ≠ 0
  | 0, f, hne => False.elim (hne (funext (fun i => Fin.elim0 i)))
  | r + 1, f, hne => by
    by_cases hlast : f (Fin.last r) = 0
    · have hne' : (fun i : Fin r => f i.castSucc) ≠ (fun _ => 0) := by
        intro heq
        apply hne
        funext i
        by_cases hli : i = Fin.last r
        · subst hli; exact hlast
        · have hlt : i.val < r := by have := i.isLt; have hne : i.val ≠ r := fun h => hli (Fin.ext h); omega
          have hj : (⟨i.val, hlt⟩ : Fin r).castSucc = i := Fin.ext rfl
          rw [← hj]
          exact congrFun heq ⟨i.val, hlt⟩
      rcases fin_exists_ne_zero (fun i : Fin r => f i.castSucc) hne' with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last r, hlast⟩

private def swapFin {n : Nat} (u v x : Fin n) : Fin n :=
  if x = u then v else if x = v then u else x

private theorem swapFin_self {n : Nat} (u v x : Fin n) :
    swapFin u v (swapFin u v x) = x := by
  dsimp [swapFin]
  by_cases h1 : x = u
  · by_cases huv : u = v <;> simp [h1, huv]
  · by_cases h2 : x = v
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem swapFin_last {m : Nat} (u : Fin (m + 1)) :
    swapFin u (Fin.last m) (Fin.last m) = u := by
  dsimp [swapFin]
  by_cases h : u = Fin.last m <;> simp [h]

private theorem no_surj_lt :
    ∀ {k : Nat} (p : Fin k → Fin (k + 1)),
      (∀ y : Fin (k + 1), ∃ x : Fin k, p x = y) → False
  | 0, p, hp => by
    rcases hp 0 with ⟨x, _⟩
    exact Fin.elim0 x
  | k + 1, p, hp => by
    rcases hp (Fin.last (k + 1)) with ⟨x₀, hx₀⟩
    let p1 := fun x : Fin (k + 1) => p (swapFin x₀ (Fin.last k) x)
    let p' : Fin k → Fin (k + 1) := fun x =>
      let val := p1 x.castSucc
      if h : val.val < k + 1 then ⟨val.val, h⟩ else ⟨0, Nat.zero_lt_succ k⟩
    apply no_surj_lt p'
    intro y
    rcases hp y.castSucc with ⟨x₁, hx₁⟩
    let x₂ := swapFin x₀ (Fin.last k) x₁
    have hx₂_ne : x₂ ≠ Fin.last k := by
      intro heq2
      have := congrArg (swapFin x₀ (Fin.last k)) heq2
      rw [swapFin_self, swapFin_last] at this
      rw [this, hx₀] at hx₁
      have := congrArg Fin.val hx₁
      simp only [Fin.val_last, Fin.val_castSucc] at this
      omega
    have hx₂_lt : x₂.val < k := by
      have := x₂.isLt
      have hne_val : x₂.val ≠ k := fun h => hx₂_ne (Fin.ext h)
      omega
    refine ⟨⟨x₂.val, hx₂_lt⟩, ?_⟩
    dsimp [p', p1]
    have hcast : (⟨x₂.val, hx₂_lt⟩ : Fin k).castSucc = x₂ := Fin.ext rfl
    have hval : p (swapFin x₀ (Fin.last k) x₂) = y.castSucc := by
      dsimp [x₂]; rw [swapFin_self, hx₁]
    split
    · apply Fin.ext; dsimp only; rw [hval]; rfl
    · exfalso; rw [hval] at *; simp only [Fin.val_castSucc] at *; exact absurd y.isLt (by omega)

private theorem fin_surj_inj_of_fin8 (f : Fin 8 → Fin 8)
    (hsurj : ∀ y : Fin 8, ∃ x : Fin 8, f x = y) :
    ∀ x₁ x₂ : Fin 8, f x₁ = f x₂ → x₁ = x₂ := by
  have gen : ∀ {n : Nat} (g : Fin n → Fin n),
      (∀ y : Fin n, ∃ x : Fin n, g x = y) →
      ∀ a b : Fin n, g a = g b → a = b := by
    intro n
    induction n with
    | zero => intro _ _ a; exact Fin.elim0 a
    | succ m _ =>
      intro g hg a b hab
      by_cases ha : a = b
      · exact ha
      · exfalso
        let g1 := fun x : Fin (m + 1) => swapFin (g a) (Fin.last m) (g (swapFin b (Fin.last m) x))
        have hg1_surj : ∀ y : Fin (m + 1), ∃ x : Fin (m + 1), g1 x = y := by
          intro y
          rcases hg (swapFin (g a) (Fin.last m) y) with ⟨x₀, hx₀⟩
          refine ⟨swapFin b (Fin.last m) x₀, ?_⟩
          dsimp [g1]
          rw [swapFin_self, hx₀, swapFin_self]
        let a' := swapFin b (Fin.last m) a
        have ha'_ne : a' ≠ Fin.last m := by
          intro heq'
          have := congrArg (swapFin b (Fin.last m)) heq'
          rw [swapFin_self, swapFin_last] at this
          exact ha this
        have hga' : g1 a' = Fin.last m := by
          dsimp [g1, a']
          rw [swapFin_self]
          dsimp [swapFin]
          by_cases hga_m : g a = Fin.last m <;> simp [hga_m]
        have hglast : g1 (Fin.last m) = Fin.last m := by
          dsimp [g1]
          rw [swapFin_last, ← hab]
          dsimp [swapFin]
          by_cases hga_m : g a = Fin.last m <;> simp [hga_m]
        cases m with
        | zero =>
          have : a' = Fin.last 0 := Fin.ext (by omega)
          exact ha'_ne this
        | succ m' =>
          have ha'_lt : a'.val < m' + 1 := by
            have := a'.isLt
            have hne_val : a'.val ≠ m' + 1 := fun h => ha'_ne (Fin.ext h)
            omega
          let a'' : Fin (m' + 1) := ⟨a'.val, ha'_lt⟩
          let p : Fin m' → Fin (m' + 1) := fun x =>
            let z : Fin (m' + 1) := swapFin a'' (Fin.last m') x.castSucc
            let v := g1 z.castSucc
            if hv : v.val < m' + 1 then ⟨v.val, hv⟩ else ⟨0, Nat.zero_lt_succ m'⟩
          apply no_surj_lt p
          intro y
          rcases hg1_surj y.castSucc with ⟨x, hx⟩
          have hx_ne_last : x ≠ Fin.last (m' + 1) := by
            intro h
            rw [h, hglast] at hx
            have := congrArg Fin.val hx
            simp only [Fin.val_last, Fin.val_castSucc] at this
            omega
          have hx_ne_a' : x ≠ a' := by
            intro h
            rw [h, hga'] at hx
            have := congrArg Fin.val hx
            simp only [Fin.val_last, Fin.val_castSucc] at this
            omega
          have hx_lt : x.val < m' + 1 := by
            have := x.isLt
            have hne_val : x.val ≠ m' + 1 := fun h => hx_ne_last (Fin.ext h)
            omega
          let x' : Fin (m' + 1) := ⟨x.val, hx_lt⟩
          let w : Fin (m' + 1) := swapFin a'' (Fin.last m') x'
          have hw_ne : w ≠ Fin.last m' := by
            intro h
            have := congrArg (swapFin a'' (Fin.last m')) h
            rw [swapFin_self, swapFin_last] at this
            apply hx_ne_a'
            exact Fin.ext (by simpa [x', a''] using congrArg Fin.val this)
          have hw_lt : w.val < m' := by
            have := w.isLt
            have hne_val : w.val ≠ m' := fun h => hw_ne (Fin.ext h)
            omega
          refine ⟨⟨w.val, hw_lt⟩, ?_⟩
          dsimp [p]
          have hcast1 : (⟨w.val, hw_lt⟩ : Fin m').castSucc = w := Fin.ext rfl
          have hval : g1 (swapFin a'' (Fin.last m') w).castSucc = y.castSucc := by
            dsimp [w]; rw [swapFin_self]
            have hcast2 : x'.castSucc = x := Fin.ext rfl
            rw [hcast2, hx]
          split
          · apply Fin.ext; dsimp only; rw [hval]; rfl
          · exfalso; rw [hval] at *; simp only [Fin.val_castSucc] at *; exact absurd y.isLt (by omega)
  exact gen f hsurj

private theorem d4Mul_assoc : ∀ x y z : Fin 8, d4Mul (d4Mul x y) z = d4Mul x (d4Mul y z) := by
  decide

private theorem d4Mul_id : ∀ x : Fin 8, d4Mul 0 x = x ∧ d4Mul x 0 = x := by
  decide

private theorem q8Mul_assoc : ∀ x y z : Fin 8, q8Mul (q8Mul x y) z = q8Mul x (q8Mul y z) := by
  decide

private theorem q8Mul_id : ∀ x : Fin 8, q8Mul 0 x = x ∧ q8Mul x 0 = x := by
  decide

private theorem chi8_class : ∀ (i : Fin 5) (x y : Fin 8),
    chi8 i (d4Mul x y) = chi8 i (d4Mul y x) ∧ chi8 i (q8Mul x y) = chi8 i (q8Mul y x) := by
  decide

private theorem chi8_orth : ∀ i j : Fin 5, charDot8 (chi8 i) (chi8 j) = if i = j then 8 else 0 := by
  decide

private theorem chi8_mul_decomp : ∀ (i j : Fin 5) (g : Fin 8),
    chi8 i g * chi8 j g = finSumInt (fun k : Fin 5 => rep5Coeff i j k * chi8 k g) := by
  decide

private theorem chi8_dim : ∀ i : Fin 5, chi8 i 0 = rep5Dim i := by
  decide

private theorem d4_ne_q8 :
    ∀ φ : Fin 8 → Fin 8,
      (∀ x y, φ (d4Mul x y) = q8Mul (φ x) (φ y)) →
      (∀ y, ∃ x, φ x = y) → False := by
  intro φ hhom hsurj
  have hinj := fin_surj_inj_of_fin8 φ hsurj
  have hid : φ 0 = 0 := by
    have h0 : φ 0 = q8Mul (φ 0) (φ 0) := by
      have := hhom 0 0
      simpa [d4Mul_id] using this
    have hidemp : ∀ y : Fin 8, y = q8Mul y y → y = 0 := by decide
    exact hidemp (φ 0) h0
  have hord2_q8 : ∀ y : Fin 8, q8Mul y y = 0 → y = 0 ∨ y = 2 := by decide
  have h4 : d4Mul 4 4 = 0 := by decide
  have h5 : d4Mul 5 5 = 0 := by decide
  have h2 : d4Mul 2 2 = 0 := by decide
  have hφ4 : φ 4 = 2 := by
    have hq : q8Mul (φ 4) (φ 4) = 0 := by rw [← hhom 4 4, h4, hid]
    rcases hord2_q8 (φ 4) hq with h0 | h2'
    · have : (4 : Fin 8) = 0 := hinj 4 0 (h0.trans hid.symm)
      contradiction
    · exact h2'
  have hφ5 : φ 5 = 2 := by
    have hq : q8Mul (φ 5) (φ 5) = 0 := by rw [← hhom 5 5, h5, hid]
    rcases hord2_q8 (φ 5) hq with h0 | h2'
    · have : (5 : Fin 8) = 0 := hinj 5 0 (h0.trans hid.symm)
      contradiction
    · exact h2'
  have : (4 : Fin 8) = 5 := hinj 4 5 (hφ4.trans hφ5.symm)
  contradiction

private theorem mat_adj {r m : Nat} (A : Fin m → Fin r → Nat) (v : Fin r → Int) (w : Fin m → Int) :
    finDotInt (matInd A w) v = finDotInt w (matRes A v) := by
  have hdot : ∀ {n : Nat} (u v : Fin n → Int), finDotInt u v = finSumInt (fun i => u i * v i) := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro u v
      simp only [finDotInt, finSumInt]
      rw [ih (fun i => u i.castSucc) (fun i => v i.castSucc)]
  rw [hdot, hdot]
  simp only [matInd, matRes]
  calc finSumInt (fun i : Fin r => finSumInt (fun j : Fin m => (A j i : Int) * w j) * v i)
      = finSumInt (fun i : Fin r => finSumInt (fun j : Fin m => ((A j i : Int) * w j) * v i)) := by
          apply finSumInt_congr; intro i; exact finSumInt_mul_right _ _
    _ = finSumInt (fun j : Fin m => finSumInt (fun i : Fin r => ((A j i : Int) * w j) * v i)) :=
          finSumInt_swap _
    _ = finSumInt (fun j : Fin m => finSumInt (fun i : Fin r => w j * ((A j i : Int) * v i))) := by
          apply finSumInt_congr; intro j; apply finSumInt_congr; intro i
          rw [Int.mul_comm (A j i : Int) (w j), Int.mul_assoc]
    _ = finSumInt (fun j : Fin m => w j * finSumInt (fun i : Fin r => (A j i : Int) * v i)) := by
          apply finSumInt_congr; intro j; exact (finSumInt_mul_left _ _).symm

private theorem mat_eff_pseudoinj_iff {r m : Nat} (A : Fin m → Fin r → Nat) :
    (∀ w : Fin m → Nat, (∃ j, 0 < w j) → matInd A (fun j => (w j : Int)) ≠ fun _ => 0) ↔
    (∀ j : Fin m, ∃ i : Fin r, 0 < A j i) := by
  constructor
  · intro h j
    let w : Fin m → Nat := fun j' => if j' = j then 1 else 0
    have hwj : 0 < w j := by simp [w]
    have hne := h w ⟨j, hwj⟩
    rcases fin_exists_ne_zero (matInd A (fun j' => (w j' : Int))) hne with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hval : matInd A (fun j' => (w j' : Int)) i = (A j i : Int) := by
      simp only [matInd]
      have hterm : ∀ j' : Fin m,
          (A j' i : Int) * (w j' : Int) = if j' = j then (A j i : Int) else 0 := by
        intro j'
        by_cases hj' : j' = j
        · subst hj'; simp [w]
        · simp [w, hj']
      rw [finSumInt_congr hterm, finSumInt_single]
    rw [hval] at hi
    omega
  · intro hA w ⟨j, hwj⟩ heq
    rcases hA j with ⟨i, hij⟩
    have h0 := congrFun heq i
    simp only [matInd] at h0
    have hnn : ∀ j' : Fin m, 0 ≤ (A j' i : Int) * (w j' : Int) := by
      intro j'
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hpos : 0 < (A j i : Int) * (w j : Int) :=
      Int.mul_pos (Int.ofNat_lt.mpr hij) (Int.ofNat_lt.mpr hwj)
    have hsum := finSumInt_pos_of_mem hnn ⟨j, hpos⟩
    omega

private theorem sl2_adj (N M : Nat) (f : Nat → Int) (g : Int → Int)
    (_hf : ∀ k : Nat, N < k → f k = 0)
    (_hg : ∀ t : Int, (M : Int) < t ∨ t < -(M : Int) → g t = 0) :
    sl2Dot N (sl2Ind M g) f = torusDot M g (sl2Res N f) := by
  simp only [sl2Dot, sl2Ind, torusDot, sl2Res]
  calc finSumInt (fun k : Fin (N + 1) =>
          finSumInt (fun t : Fin (2 * M + 1) =>
            g ((t.val : Int) - (M : Int)) * sl2ResCoeff k.val ((t.val : Int) - (M : Int))) * f k.val)
      = finSumInt (fun k : Fin (N + 1) =>
          finSumInt (fun t : Fin (2 * M + 1) =>
            (g ((t.val : Int) - (M : Int)) * sl2ResCoeff k.val ((t.val : Int) - (M : Int))) * f k.val)) := by
          apply finSumInt_congr; intro k; exact finSumInt_mul_right _ _
    _ = finSumInt (fun t : Fin (2 * M + 1) =>
          finSumInt (fun k : Fin (N + 1) =>
            (g ((t.val : Int) - (M : Int)) * sl2ResCoeff k.val ((t.val : Int) - (M : Int))) * f k.val)) :=
          finSumInt_swap _
    _ = finSumInt (fun t : Fin (2 * M + 1) =>
          finSumInt (fun k : Fin (N + 1) =>
            g ((t.val : Int) - (M : Int)) * (f k.val * sl2ResCoeff k.val ((t.val : Int) - (M : Int))))) := by
          apply finSumInt_congr; intro t; apply finSumInt_congr; intro k
          rw [Int.mul_assoc, Int.mul_comm (sl2ResCoeff k.val _) (f k.val)]
    _ = finSumInt (fun t : Fin (2 * M + 1) =>
          g ((t.val : Int) - (M : Int)) *
            finSumInt (fun k : Fin (N + 1) => f k.val * sl2ResCoeff k.val ((t.val : Int) - (M : Int)))) := by
          apply finSumInt_congr; intro t; exact (finSumInt_mul_left _ _).symm

private theorem sl2ResCoeff_nonneg (k : Nat) (t : Int) : 0 ≤ sl2ResCoeff k t := by
  simp only [sl2ResCoeff]
  split <;> omega

private theorem sl2_eff_pseudoinj (M : Nat) (g : Int → Nat)
    (hg : ∃ t : Int, Int.natAbs t ≤ M ∧ 0 < g t) :
    sl2Ind M (fun t => (g t : Int)) ≠ fun _ => 0 := by
  intro heq
  rcases hg with ⟨t, htM, hgt⟩
  have hidx_lt : (Int.toNat (t + (M : Int))) < 2 * M + 1 := by omega
  let idx : Fin (2 * M + 1) := ⟨Int.toNat (t + (M : Int)), hidx_lt⟩
  have hidx_val : (idx.val : Int) - (M : Int) = t := by
    dsimp [idx]; omega
  have h0 := congrFun heq (Int.natAbs t)
  simp only [sl2Ind] at h0
  have hnn : ∀ s : Fin (2 * M + 1),
      0 ≤ (g ((s.val : Int) - (M : Int)) : Int) * sl2ResCoeff (Int.natAbs t) ((s.val : Int) - (M : Int)) := by
    intro s
    exact Int.mul_nonneg (Int.natCast_nonneg _) (sl2ResCoeff_nonneg _ _)
  have hcoeff : sl2ResCoeff (Int.natAbs t) t = 1 := by
    simp [sl2ResCoeff]
  have hpos : 0 < (g ((idx.val : Int) - (M : Int)) : Int) *
      sl2ResCoeff (Int.natAbs t) ((idx.val : Int) - (M : Int)) := by
    rw [hidx_val, hcoeff, Int.mul_one]
    exact Int.ofNat_lt.mpr hgt
  have hsum := finSumInt_pos_of_mem hnn ⟨idx, hpos⟩
  omega

private theorem sl2_virtual_ker (M : Nat) (m : Int) (hm : 0 < m) (hmM : m ≤ (M : Int)) :
    sl2Ind M (fun t => if t = m then 1 else if t = -m then -1 else 0) = fun _ => 0 := by
  funext k
  simp only [sl2Ind]
  let idxPos : Fin (2 * M + 1) := ⟨Int.toNat (m + (M : Int)), by omega⟩
  let idxNeg : Fin (2 * M + 1) := ⟨Int.toNat (-m + (M : Int)), by omega⟩
  have hpos_val : (idxPos.val : Int) - (M : Int) = m := by dsimp [idxPos]; omega
  have hneg_val : (idxNeg.val : Int) - (M : Int) = -m := by dsimp [idxNeg]; omega
  have hne_idx : idxPos ≠ idxNeg := by
    intro h
    have := congrArg Fin.val h
    dsimp [idxPos, idxNeg] at this
    omega
  have hcoeff_eq : sl2ResCoeff k m = sl2ResCoeff k (-m) := by
    simp only [sl2ResCoeff, Int.natAbs_neg]
  have hsplit : ∀ s : Fin (2 * M + 1),
      (if (s.val : Int) - (M : Int) = m then (1 : Int)
        else if (s.val : Int) - (M : Int) = -m then -1 else 0) *
        sl2ResCoeff k ((s.val : Int) - (M : Int)) =
      (if s = idxPos then sl2ResCoeff k m else 0) +
      (if s = idxNeg then -sl2ResCoeff k m else 0) := by
    intro s
    by_cases hp : s = idxPos
    · subst hp
      rw [hpos_val, if_pos rfl, if_pos rfl, if_neg hne_idx, Int.one_mul, Int.add_zero]
    · by_cases hn : s = idxNeg
      · subst hn
        have hne_val : -m ≠ m := by omega
        rw [hneg_val, if_neg hne_val, if_pos rfl, if_neg hp, if_pos rfl,
          ← hcoeff_eq, Int.zero_add, Int.neg_mul, Int.one_mul]
      · have hne1 : (s.val : Int) - (M : Int) ≠ m := by
          intro h; apply hp; exact Fin.ext (by dsimp [idxPos]; omega)
        have hne2 : (s.val : Int) - (M : Int) ≠ -m := by
          intro h; apply hn; exact Fin.ext (by dsimp [idxNeg]; omega)
        rw [if_neg hne1, if_neg hne2, if_neg hp, if_neg hn, Int.zero_mul, Int.add_zero]
  rw [finSumInt_congr hsplit, finSumInt_add, finSumInt_single, finSumInt_single, Int.add_right_neg]

private theorem sl2_ne_pgl2_dim :
    ∀ φ : Nat → Nat, (∀ k : Nat, pgl2Dim (φ k) = sl2Dim k) → False := by
  intro φ h
  have h1 := h 1
  simp only [pgl2Dim, sl2Dim] at h1
  omega

private theorem pgl2_sl2Torus_not_eff_pseudoinj (M : Nat) :
    pgl2IndViaSL2Torus M (fun t => if t = 1 then 1 else 0) = fun _ => 0 := by
  funext m
  simp only [pgl2IndViaSL2Torus]
  apply finSumInt_eq_zero; intro t
  by_cases ht : (t.val : Int) - (M : Int) = 1
  · rw [ht, if_pos rfl, Int.one_mul]
    simp only [sl2ResCoeff]
    rw [if_neg (by intro ⟨_, hmod⟩; omega)]
  · rw [if_neg ht, Int.zero_mul]

private theorem pgl2_pgl2Torus_eff_pseudoinj (M : Nat) (g : Int → Nat)
    (hg : ∃ t : Int, Int.natAbs t ≤ M ∧ 0 < g t) :
    pgl2IndViaPGL2Torus M (fun t => (g t : Int)) ≠ fun _ => 0 := by
  intro heq
  rcases hg with ⟨t, htM, hgt⟩
  have hidx_lt : (Int.toNat (t + (M : Int))) < 2 * M + 1 := by omega
  let idx : Fin (2 * M + 1) := ⟨Int.toNat (t + (M : Int)), hidx_lt⟩
  have hidx_val : (idx.val : Int) - (M : Int) = t := by dsimp [idx]; omega
  have h0 := congrFun heq (Int.natAbs t)
  simp only [pgl2IndViaPGL2Torus] at h0
  have hnn : ∀ s : Fin (2 * M + 1),
      0 ≤ (g ((s.val : Int) - (M : Int)) : Int) * sl2ResCoeff (2 * Int.natAbs t) (2 * ((s.val : Int) - (M : Int))) := by
    intro s
    exact Int.mul_nonneg (Int.natCast_nonneg _) (sl2ResCoeff_nonneg _ _)
  have hcoeff : sl2ResCoeff (2 * Int.natAbs t) (2 * t) = 1 := by
    simp only [sl2ResCoeff]
    rw [if_pos (by
      have habs : Int.natAbs (2 * t) = 2 * Int.natAbs t := by omega
      rw [habs]
      exact ⟨Nat.le_refl _, by simp⟩)]
  have hpos : 0 < (g ((idx.val : Int) - (M : Int)) : Int) *
      sl2ResCoeff (2 * Int.natAbs t) (2 * ((idx.val : Int) - (M : Int))) := by
    rw [hidx_val, hcoeff, Int.mul_one]
    exact Int.ofNat_lt.mpr hgt
  have hsum := finSumInt_pos_of_mem hnn ⟨idx, hpos⟩
  omega

end OMA.P_mo_348303

theorem OMA.solution : type_of% @OMA.S_mo_348303.main :=
  ⟨OMA.P_mo_348303.d4Mul_assoc,
   OMA.P_mo_348303.d4Mul_id,
   OMA.P_mo_348303.q8Mul_assoc,
   OMA.P_mo_348303.q8Mul_id,
   OMA.P_mo_348303.chi8_class,
   OMA.P_mo_348303.chi8_orth,
   OMA.P_mo_348303.chi8_mul_decomp,
   OMA.P_mo_348303.chi8_dim,
   OMA.P_mo_348303.d4_ne_q8,
   fun A v w => OMA.P_mo_348303.mat_adj A v w,
   fun A => OMA.P_mo_348303.mat_eff_pseudoinj_iff A,
   OMA.P_mo_348303.sl2_adj,
   OMA.P_mo_348303.sl2_eff_pseudoinj,
   OMA.P_mo_348303.sl2_virtual_ker,
   OMA.P_mo_348303.sl2_ne_pgl2_dim,
   OMA.P_mo_348303.pgl2_sl2Torus_not_eff_pseudoinj,
   OMA.P_mo_348303.pgl2_pgl2Torus_eff_pseudoinj⟩
