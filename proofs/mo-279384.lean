import OMAStatements.S_mo_279384

namespace OMA.S_mo_279384

/-! ## General `finSum` Helpers -/

private lemma finSum_congr {R : Type} [Add R] [Zero R] :
    ∀ (n : Nat) (f g : Fin n → R), (∀ i, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      dsimp only [finSum]
      rw [finSum_congr n _ _ (fun i => h _), h _]

private lemma finSum_zero {R : Type} [CommRing R] :
    ∀ (n : Nat) (f : Fin n → R), (∀ i, f i = 0) → finSum n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
      dsimp only [finSum]
      rw [finSum_zero n _ (fun i => h _), h _, add_zero]

private lemma finSum_add {R : Type} [CommRing R] :
    ∀ (n : Nat) (f g : Fin n → R),
      finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => by dsimp only [finSum]; ring
  | n + 1, f, g => by
      dsimp only [finSum]
      rw [finSum_add n]
      ring

private lemma finSum_neg {R : Type} [CommRing R] :
    ∀ (n : Nat) (f : Fin n → R),
      finSum n (fun i => -f i) = -finSum n f
  | 0, _ => by dsimp only [finSum]; ring
  | n + 1, f => by
      dsimp only [finSum]
      rw [finSum_neg n]
      ring

private lemma finSum_mul_left {R : Type} [CommRing R] (a : R) :
    ∀ (n : Nat) (f : Fin n → R),
      finSum n (fun i => a * f i) = a * finSum n f
  | 0, _ => by dsimp only [finSum]; ring
  | n + 1, f => by
      dsimp only [finSum]
      rw [finSum_mul_left a n]
      ring

private lemma finSum_mul_right {R : Type} [CommRing R] (a : R) :
    ∀ (n : Nat) (f : Fin n → R),
      finSum n (fun i => f i * a) = finSum n f * a
  | 0, _ => by dsimp only [finSum]; ring
  | n + 1, f => by
      dsimp only [finSum]
      rw [finSum_mul_right a n]
      ring

private lemma finSum_single {R : Type} [CommRing R] :
    ∀ (n : Nat) (j : Fin n) (v : R) (f : Fin n → R),
      (∀ i, f i = if i = j then v else 0) → finSum n f = v
  | 0, j, _, _, _ => Fin.elim0 j
  | n + 1, ⟨k, hk⟩, v, f, h => by
      dsimp only [finSum]
      by_cases hlt : k < n
      · have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
          rw [h]
          have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨k, hk⟩ := by
            intro heq; cases heq; omega
          simp [hne]
        rw [hlast, add_zero]
        apply finSum_single n ⟨k, hlt⟩ v
        intro ⟨i, hi⟩
        rw [h]
        by_cases hik : i = k
        · subst hik; simp
        · have hne1 : (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (n + 1)) ≠ ⟨k, hk⟩ := by
            intro heq; cases heq; exact hik rfl
          have hne2 : (⟨i, hi⟩ : Fin n) ≠ ⟨k, hlt⟩ := by
            intro heq; cases heq; exact hik rfl
          simp [hne1, hne2]
      · have hkn : k = n := by omega
        subst k
        have hprev : finSum n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = 0 := by
          apply finSum_zero
          intro ⟨i, hi⟩
          rw [h]
          have hne : (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (n + 1)) ≠ ⟨n, hk⟩ := by
            intro heq; cases heq; omega
          simp [hne]
        rw [hprev, zero_add, h]
        simp

private lemma finSum_succ_head {R : Type} [CommRing R] :
    ∀ (n : Nat) (f : Fin (n + 1) → R),
      finSum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
  | 0, f => by
      dsimp only [finSum]
      ring
  | n + 1, f => by
      rw [show finSum (n + 1 + 1) f =
        finSum (n + 1) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n + 1, Nat.lt_succ_self _⟩ from rfl]
      rw [finSum_succ_head n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      dsimp only [finSum]
      ring

private def finAppend {α : Type} {a b : Nat} (f : Fin a → α) (g : Fin b → α) : Fin (a + b) → α :=
  fun i => if h : i.1 < a then f ⟨i.1, h⟩ else g ⟨i.1 - a, by omega⟩

private lemma finAppend_left {α : Type} {a b : Nat} (f : Fin a → α) (g : Fin b → α) (i : Fin a) :
    finAppend f g ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩ = f i := by
  dsimp only [finAppend]
  rw [dif_pos i.2]

private lemma finAppend_right {α : Type} {a b : Nat} (f : Fin a → α) (g : Fin b → α) (j : Fin b) :
    finAppend f g ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩ = g j := by
  dsimp only [finAppend]
  have hnot : ¬ (a + j.1 < a) := by omega
  rw [dif_neg hnot]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private lemma finSum_append {R : Type} [CommRing R] {a : Nat} :
    ∀ (b : Nat) (f : Fin a → R) (g : Fin b → R),
      finSum (a + b) (finAppend f g) = finSum a f + finSum b g
  | 0, f, g => by
      change finSum a (finAppend f g) = finSum a f + 0
      rw [add_zero]
      apply finSum_congr
      intro i
      dsimp only [finAppend]
      rw [dif_pos i.2]
  | b + 1, f, g => by
      change finSum (a + b) (fun i => finAppend f g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
             finAppend f g ⟨a + b, Nat.lt_succ_self (a + b)⟩ =
             finSum a f + (finSum b (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g ⟨b, Nat.lt_succ_self b⟩)
      have hlast : finAppend f g ⟨a + b, Nat.lt_succ_self (a + b)⟩ = g ⟨b, Nat.lt_succ_self b⟩ := by
        dsimp only [finAppend]
        have hnot : ¬ (a + b < a) := by omega
        rw [dif_neg hnot]
        congr 1
        apply Fin.ext
        dsimp only
        omega
      have hprev : (fun i : Fin (a + b) => finAppend f g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
          finAppend f (fun j : Fin b => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := rfl
      rw [hlast, hprev, finSum_append b f (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)]
      exact add_assoc _ _ _

private def finFlatten {α : Type} : (n₁ n₂ : Nat) → (Fin n₁ → Fin n₂ → α) → Fin (n₁ * n₂) → α
  | _, 0, _ => fun i => Fin.elim0 i
  | n₁, n₂ + 1, f =>
      finAppend (finFlatten n₁ n₂ (fun i j => f i ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
                (fun i => f i ⟨n₂, Nat.lt_succ_self n₂⟩)

private lemma finFlatten_mem {α : Type} (P : α → Prop) :
    ∀ (n₁ n₂ : Nat) (f : Fin n₁ → Fin n₂ → α),
      (∀ i j, P (f i j)) → ∀ idx : Fin (n₁ * n₂), P (finFlatten n₁ n₂ f idx)
  | _, 0, _, _, idx => Fin.elim0 idx
  | n₁, n₂ + 1, f, hP, idx => by
      dsimp only [finFlatten, finAppend]
      split
      · rename_i h
        exact finFlatten_mem P n₁ n₂ (fun i j => f i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (fun i j => hP i _) ⟨idx.1, h⟩
      · exact hP _ ⟨n₂, Nat.lt_succ_self n₂⟩

private lemma finFlatten_hit {α : Type} (P : α → Prop) :
    ∀ (n₁ n₂ : Nat) (f : Fin n₁ → Fin n₂ → α),
      (∀ idx : Fin (n₁ * n₂), P (finFlatten n₁ n₂ f idx)) → ∀ i j, P (f i j)
  | _, 0, _, _, _, j => Fin.elim0 j
  | n₁, n₂ + 1, f, hP, i, ⟨k, hk⟩ => by
      by_cases hlt : k < n₂
      · apply finFlatten_hit P n₁ n₂ (fun a b => f a ⟨b.1, Nat.lt_succ_of_lt b.2⟩) _ i ⟨k, hlt⟩
        intro idx
        have h := hP ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (Nat.le_add_right (n₁ * n₂) n₁)⟩
        dsimp only [finFlatten] at h
        rw [finAppend_left] at h
        exact h
      · have hkn : k = n₂ := by omega
        subst k
        have h := hP ⟨n₁ * n₂ + i.1, Nat.add_lt_add_left i.2 (n₁ * n₂)⟩
        dsimp only [finFlatten, finAppend] at h
        split at h
        · rename_i hlt'
          change n₁ * n₂ + i.1 < n₁ * n₂ at hlt'
          omega
        · have hi_eq : (⟨n₁ * n₂ + i.1 - n₁.mul n₂, by
              change n₁ * n₂ + i.1 - n₁ * n₂ < n₁; omega⟩ : Fin n₁) = i :=
            Fin.ext (by change n₁ * n₂ + i.1 - n₁ * n₂ = i.1; omega)
          rw [hi_eq] at h
          exact h

private lemma finSum_flatten {R : Type} [CommRing R] :
    ∀ (n₁ n₂ : Nat) (f : Fin n₁ → Fin n₂ → R),
      finSum (n₁ * n₂) (finFlatten n₁ n₂ f) = finSum n₁ (fun i => finSum n₂ (fun j => f i j))
  | n₁, 0, _ => by
      dsimp only [finSum]
      symm
      exact finSum_zero n₁ _ (fun _ => rfl)
  | n₁, n₂ + 1, f => by
      change finSum (n₁ * n₂ + n₁)
        (finAppend (finFlatten n₁ n₂ (fun i j => f i ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
                   (fun i => f i ⟨n₂, Nat.lt_succ_self n₂⟩)) = _
      rw [finSum_append n₁, finSum_flatten n₁ n₂, ← finSum_add]
      rfl

private lemma finFlatten_mul {R : Type} [CommRing R] :
    ∀ (n₁ n₂ : Nat) (a : Fin n₁ → Fin n₂ → R) (b : Fin n₁ → Fin n₂ → R),
      (fun idx => finFlatten n₁ n₂ a idx * finFlatten n₁ n₂ b idx) =
      finFlatten n₁ n₂ (fun i j => a i j * b i j)
  | _, 0, _, _ => by funext idx; exact Fin.elim0 idx
  | n₁, n₂ + 1, a, b => by
      funext idx
      dsimp only [finFlatten, finAppend]
      by_cases h : idx.1 < n₁.mul n₂
      · rw [dif_pos h, dif_pos h, dif_pos h]
        exact congrFun (finFlatten_mul n₁ n₂ (fun i j => a i ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
          (fun i j => b i ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ⟨idx.1, h⟩
      · rw [dif_neg h, dif_neg h, dif_neg h]

private lemma finFlatten_comp {α β : Type} (g : α → β) :
    ∀ (n₁ n₂ : Nat) (f : Fin n₁ → Fin n₂ → α),
      (fun idx => g (finFlatten n₁ n₂ f idx)) = finFlatten n₁ n₂ (fun i j => g (f i j))
  | _, 0, _ => by funext idx; exact Fin.elim0 idx
  | n₁, n₂ + 1, f => by
      funext idx
      dsimp only [finFlatten, finAppend]
      by_cases h : idx.1 < n₁.mul n₂
      · rw [dif_pos h, dif_pos h]
        exact congrFun (finFlatten_comp g n₁ n₂ (fun i j => f i ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ⟨idx.1, h⟩
      · rw [dif_neg h, dif_neg h]

/-! ## Part 1 Proof: Finite Algebraic Subalgebras and Subfields -/

private lemma ringMap_neg {A B : Type} [CommRing A] [CommRing B] (φ : RingMap A B) (a : A) :
    φ.toFun (-a) = -φ.toFun a := by
  have h := φ.map_add a (-a)
  rw [add_neg_cancel, φ.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma isSubalg_finSum {k K : Type} [CommRing k] [CommRing K]
    {ι : RingMap k K} {S : K → Prop} (hS : IsSubalg ι S) :
    ∀ (n : Nat) (g : Fin n → K), (∀ i, S (g i)) → S (finSum n g)
  | 0, _, _ => by
      dsimp only [finSum]
      rw [← ι.map_zero]
      exact hS.1 0
  | n + 1, g, hg => by
      dsimp only [finSum]
      exact hS.2.1 _ _ (isSubalg_finSum hS n _ (fun i => hg _)) (hg _)

private lemma isSubalg_pow {k K : Type} [CommRing k] [CommRing K]
    {ι : RingMap k K} {S : K → Prop} (hS : IsSubalg ι S) {x : K} (hx : S x) :
    ∀ m : Nat, S (x ^ m)
  | 0 => by
      rw [pow_zero, ← ι.map_one]
      exact hS.1 1
  | m + 1 => by
      rw [pow_succ]
      exact hS.2.2.2 _ _ (isSubalg_pow hS hx m) hx

private lemma baseSubalg {k K : Type} [CommRing k] [CommRing K] (ι : RingMap k K) :
    ∃ S : K → Prop, FinSpanSubalg ι S := by
  let S : K → Prop := fun x => ∃ a : k, x = ι.toFun a
  refine ⟨S, ⟨⟨?_, ?_, ?_, ?_⟩, 1, fun _ => (1 : K), ?_, ?_⟩⟩
  · intro a; exact ⟨a, rfl⟩
  · intro x y ⟨a, ha⟩ ⟨b, hb⟩; subst ha; subst hb; exact ⟨a + b, (ι.map_add a b).symm⟩
  · intro x ⟨a, ha⟩; subst ha; exact ⟨-a, (ringMap_neg ι a).symm⟩
  · intro x y ⟨a, ha⟩ ⟨b, hb⟩; subst ha; subst hb; exact ⟨a * b, (ι.map_mul a b).symm⟩
  · intro _; exact ⟨1, ι.map_one.symm⟩
  · intro x ⟨a, ha⟩
    refine ⟨fun _ => a, ?_⟩
    dsimp only [finSum]
    rw [zero_add, mul_one]
    exact ha

private lemma singleAlgSubalg {k K : Type} [CommRing k] [CommRing K]
    (ι : RingMap k K) (α : K) (halg : IsAlgOver ι α) :
    ∃ S : K → Prop, FinSpanSubalg ι S ∧ S α := by
  rcases halg with ⟨d, c, hd1, hrel⟩
  let S : K → Prop := fun x => ∃ a : Fin d → k, x = finSum d (fun i => ι.toFun (a i) * α ^ i.1)
  have hadd : ∀ x y, S x → S y → S (x + y) := by
    intro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨fun i => a i + b i, ?_⟩
    rw [ha, hb, ← finSum_add]
    apply finSum_congr
    intro i
    rw [ι.map_add]
    ring
  have hneg : ∀ x, S x → S (-x) := by
    intro x ⟨a, ha⟩
    refine ⟨fun i => -a i, ?_⟩
    rw [ha, ← finSum_neg]
    apply finSum_congr
    intro i
    rw [ringMap_neg]
    ring
  have hsmul : ∀ (r : k) (x : K), S x → S (ι.toFun r * x) := by
    intro r x ⟨a, ha⟩
    refine ⟨fun i => r * a i, ?_⟩
    rw [ha, ← finSum_mul_left]
    apply finSum_congr
    intro i
    rw [ι.map_mul]
    ring
  have hbase : ∀ a : k, S (ι.toFun a) := by
    intro a
    refine ⟨fun i => if i = ⟨0, hd1⟩ then a else 0, ?_⟩
    symm
    apply finSum_single d ⟨0, hd1⟩ (ι.toFun a)
    intro i
    by_cases hi : i = ⟨0, hd1⟩
    · subst hi; simp
    · simp [hi, ι.map_zero]
  have hpow_lt : ∀ i : Fin d, S (α ^ i.1) := by
    intro i
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    symm
    apply finSum_single d i (α ^ i.1)
    intro j
    by_cases hj : j = i
    · subst hj; simp [ι.map_one]
    · simp [hj, ι.map_zero]
  have hpow_d : S (α ^ d) := ⟨c, hrel⟩
  have hsum_mem : ∀ (n : Nat) (g : Fin n → K), (∀ i, S (g i)) → S (finSum n g) := by
    intro n
    induction n with
    | zero =>
      intro _ _; dsimp only [finSum]; rw [← ι.map_zero]; exact hbase 0
    | succ n ih =>
      intro g hg; dsimp only [finSum]; exact hadd _ _ (ih _ (fun i => hg _)) (hg _)
  have hmul_alpha : ∀ x, S x → S (x * α) := by
    intro x ⟨a, ha⟩
    rw [ha, ← finSum_mul_right]
    apply hsum_mem
    intro i
    have hstep : ι.toFun (a i) * α ^ i.1 * α = ι.toFun (a i) * α ^ (i.1 + 1) := by
      rw [pow_succ]; ring
    rw [hstep]
    apply hsmul
    by_cases hlt : i.1 + 1 < d
    · exact hpow_lt ⟨i.1 + 1, hlt⟩
    · have heq : i.1 + 1 = d := by omega
      rw [heq]
      exact hpow_d
  have hmul_pow : ∀ (m : Nat) (x : K), S x → S (x * α ^ m) := by
    intro m
    induction m with
    | zero => intro x hx; rw [pow_zero, mul_one]; exact hx
    | succ m ih =>
      intro x hx
      rw [pow_succ, ← mul_assoc]
      exact hmul_alpha _ (ih x hx)
  have hmul : ∀ x y, S x → S y → S (x * y) := by
    intro x y hx ⟨b, hb⟩
    rw [hb, ← finSum_mul_left]
    apply hsum_mem
    intro i
    have hstep : x * (ι.toFun (b i) * α ^ i.1) = ι.toFun (b i) * (x * α ^ i.1) := by ring
    rw [hstep]
    exact hsmul (b i) _ (hmul_pow i.1 x hx)
  have hα : S α := by
    have h1 : α = α ^ 1 := (pow_one α).symm
    rw [h1]
    by_cases hgt : 1 < d
    · exact hpow_lt ⟨1, hgt⟩
    · have hd_eq : d = 1 := by omega
      rw [← hd_eq]
      exact hpow_d
  exact ⟨S, ⟨⟨hbase, hadd, hneg, hmul⟩, d, fun i => α ^ i.1, hpow_lt, fun x hx => hx⟩, hα⟩

private lemma compositumSubalg {k K : Type} [CommRing k] [CommRing K]
    (ι : RingMap k K) (S₁ S₂ : K → Prop)
    (h1 : FinSpanSubalg ι S₁) (h2 : FinSpanSubalg ι S₂) :
    ∃ S : K → Prop, FinSpanSubalg ι S ∧ (∀ x, S₁ x → S x) ∧ (∀ y, S₂ y → S y) := by
  rcases h1 with ⟨hsub1, n₁, b₁, hb₁, hspan1⟩
  rcases h2 with ⟨hsub2, n₂, b₂, hb₂, hspan2⟩
  let S : K → Prop := fun x =>
    ∃ c : Fin n₁ → Fin n₂ → k,
      x = finSum n₁ (fun i => finSum n₂ (fun j => ι.toFun (c i j) * (b₁ i * b₂ j)))
  have hadd : ∀ x y, S x → S y → S (x + y) := by
    intro x y ⟨c₁, hx⟩ ⟨c₂, hy⟩
    refine ⟨fun i j => c₁ i j + c₂ i j, ?_⟩
    rw [hx, hy, ← finSum_add]
    apply finSum_congr
    intro i
    rw [← finSum_add]
    apply finSum_congr
    intro j
    rw [ι.map_add]
    ring
  have hneg : ∀ x, S x → S (-x) := by
    intro x ⟨c, hx⟩
    refine ⟨fun i j => -c i j, ?_⟩
    rw [hx, ← finSum_neg]
    apply finSum_congr
    intro i
    rw [← finSum_neg]
    apply finSum_congr
    intro j
    rw [ringMap_neg]
    ring
  have hsmul : ∀ (r : k) (x : K), S x → S (ι.toFun r * x) := by
    intro r x ⟨c, hx⟩
    refine ⟨fun i j => r * c i j, ?_⟩
    rw [hx, ← finSum_mul_left]
    apply finSum_congr
    intro i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j
    rw [ι.map_mul]
    ring
  have hmul_S1_S2 : ∀ x y, S₁ x → S₂ y → S (x * y) := by
    intro x y hx hy
    obtain ⟨a, ha⟩ := hspan1 x hx
    obtain ⟨d, hd⟩ := hspan2 y hy
    refine ⟨fun i j => a i * d j, ?_⟩
    rw [ha, hd, ← finSum_mul_right]
    apply finSum_congr
    intro i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j
    rw [ι.map_mul]
    ring
  have hsub1_S : ∀ x, S₁ x → S x := by
    intro x hx
    have h1_mem : S₂ 1 := by rw [← ι.map_one]; exact hsub2.1 1
    rw [← mul_one x]
    exact hmul_S1_S2 x 1 hx h1_mem
  have hsub2_S : ∀ y, S₂ y → S y := by
    intro y hy
    have h1_mem : S₁ 1 := by rw [← ι.map_one]; exact hsub1.1 1
    rw [← one_mul y]
    exact hmul_S1_S2 1 y h1_mem hy
  have hbase : ∀ a : k, S (ι.toFun a) := fun a => hsub1_S _ (hsub1.1 a)
  have hsum_mem : ∀ (n : Nat) (g : Fin n → K), (∀ i, S (g i)) → S (finSum n g) := by
    intro n
    induction n with
    | zero => intro _ _; dsimp only [finSum]; rw [← ι.map_zero]; exact hbase 0
    | succ n ih => intro g hg; dsimp only [finSum]; exact hadd _ _ (ih _ (fun i => hg _)) (hg _)
  have hmul : ∀ x y, S x → S y → S (x * y) := by
    intro x y ⟨c₁, hx⟩ ⟨c₂, hy⟩
    rw [hx, ← finSum_mul_right]
    apply hsum_mem
    intro i₁
    rw [← finSum_mul_right]
    apply hsum_mem
    intro j₁
    rw [hy, ← finSum_mul_left]
    apply hsum_mem
    intro i₂
    rw [← finSum_mul_left]
    apply hsum_mem
    intro j₂
    have hrearr :
        ι.toFun (c₁ i₁ j₁) * (b₁ i₁ * b₂ j₁) * (ι.toFun (c₂ i₂ j₂) * (b₁ i₂ * b₂ j₂)) =
        ι.toFun (c₁ i₁ j₁ * c₂ i₂ j₂) * ((b₁ i₁ * b₁ i₂) * (b₂ j₁ * b₂ j₂)) := by
      rw [ι.map_mul]; ring
    rw [hrearr]
    exact hsmul _ _ (hmul_S1_S2 _ _ (hsub1.2.2.2 _ _ (hb₁ i₁) (hb₁ i₂)) (hsub2.2.2.2 _ _ (hb₂ j₁) (hb₂ j₂)))
  let B : Fin (n₁ * n₂) → K := finFlatten n₁ n₂ (fun i j => b₁ i * b₂ j)
  refine ⟨S, ⟨⟨hbase, hadd, hneg, hmul⟩, n₁ * n₂, B, ?_, ?_⟩, hsub1_S, hsub2_S⟩
  · exact finFlatten_mem S n₁ n₂ (fun i j => b₁ i * b₂ j) (fun i j => hmul_S1_S2 _ _ (hb₁ i) (hb₂ j))
  · intro x ⟨c, hx⟩
    refine ⟨finFlatten n₁ n₂ c, ?_⟩
    rw [hx, ← finSum_flatten n₁ n₂]
    apply finSum_congr
    intro idx
    have h1 := congrFun (finFlatten_comp ι.toFun n₁ n₂ c) idx
    have h2 := congrFun (finFlatten_mul n₁ n₂ (fun i j => ι.toFun (c i j)) (fun i j => b₁ i * b₂ j)) idx
    dsimp only [B]
    rw [h1, h2]

private lemma finTupleSubalg {k K : Type} [CommRing k] [CommRing K] (ι : RingMap k K) :
    ∀ (s : Nat) (f : Fin s → K),
      (∀ i : Fin s, IsAlgOver ι (f i)) →
      ∃ S : K → Prop, FinSpanSubalg ι S ∧ ∀ i : Fin s, S (f i)
  | 0, _, _ => by
      obtain ⟨S, hS⟩ := baseSubalg ι
      exact ⟨S, hS, fun i => Fin.elim0 i⟩
  | s + 1, f, halg => by
      obtain ⟨S₁, hS₁, hmem₁⟩ := finTupleSubalg ι s (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => halg _)
      obtain ⟨S₂, hS₂, hmem₂⟩ := singleAlgSubalg ι (f ⟨s, Nat.lt_succ_self s⟩) (halg _)
      obtain ⟨S, hS, hsub₁, hsub₂⟩ := compositumSubalg ι S₁ S₂ hS₁ hS₂
      refine ⟨S, hS, fun ⟨i, hi⟩ => ?_⟩
      by_cases hlt : i < s
      · exact hsub₁ _ (hmem₁ ⟨i, hlt⟩)
      · have his : i = s := by omega
        subst i
        exact hsub₂ _ hmem₂

private theorem part1_proof : Part1 := by
  constructor
  · intro k K _ _ ι s f halg
    exact finTupleSubalg ι s f halg
  · intro k K _ _ ι S x hS hx ⟨d, c, hc0, hrel⟩
    have hc0k : c ⟨0, Nat.zero_lt_succ d⟩ ≠ 0 := by
      intro h
      apply hc0
      rw [h, ι.map_zero]
    let c₀ : k := c ⟨0, Nat.zero_lt_succ d⟩
    let q : K := x ^ d + finSum d (fun i => ι.toFun (c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) * x ^ i.1)
    have hq_mem : S q := by
      apply hS.2.1
      · exact isSubalg_pow hS hx d
      · apply isSubalg_finSum hS
        intro i
        exact hS.2.2.2 _ _ (hS.1 _) (isSubalg_pow hS hx i.1)
    have hsplit : x ^ (d + 1) + finSum (d + 1) (fun i => ι.toFun (c i) * x ^ i.1) =
        ι.toFun c₀ + x * q := by
      rw [finSum_succ_head]
      dsimp only [q, c₀]
      rw [pow_zero, mul_one, pow_succ, mul_add, ← finSum_mul_left]
      have hcongr : finSum d (fun i => ι.toFun (c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) * x ^ (i.1 + 1)) =
          finSum d (fun i => x * (ι.toFun (c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) * x ^ i.1)) := by
        apply finSum_congr
        intro i
        rw [pow_succ]
        ring
      rw [hcongr]
      ring
    rw [hsplit] at hrel
    have hinv_c₀ : ι.toFun c₀⁻¹ * ι.toFun c₀ = 1 := by
      rw [← ι.map_mul, inv_mul_cancel₀ hc0k, ι.map_one]
    let y : K := -(ι.toFun c₀⁻¹ * q)
    have hy_mem : S y := hS.2.2.1 _ (hS.2.2.2 _ _ (hS.1 c₀⁻¹) hq_mem)
    have hxy : x * y = 1 := by
      dsimp only [y]
      have hxq : x * q = -ι.toFun c₀ := eq_neg_of_add_eq_zero_right hrel
      calc
        x * -(ι.toFun c₀⁻¹ * q) = -(ι.toFun c₀⁻¹ * (x * q)) := by ring
        _ = -(ι.toFun c₀⁻¹ * -ι.toFun c₀) := by rw [hxq]
        _ = ι.toFun c₀⁻¹ * ι.toFun c₀ := by ring
        _ = 1 := hinv_c₀
    have hxne : x ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hxy
      exact zero_ne_one hxy
    have hy_eq : x⁻¹ = y := by
      calc
        x⁻¹ = x⁻¹ * 1 := (mul_one x⁻¹).symm
        _ = x⁻¹ * (x * y) := by rw [hxy]
        _ = (x⁻¹ * x) * y := (mul_assoc _ _ _).symm
        _ = 1 * y := by rw [inv_mul_cancel₀ hxne]
        _ = y := one_mul y
    rw [hy_eq]
    exact hy_mem

/-! ## Part 2 Proof: Descent of Finite Presentation Matrices -/

private theorem part2_proof : Part2 := by
  intro k K _ _ ι r m p M halg
  let M1 : Fin (r * m) → Fin p → K := finFlatten r m M
  let M2 : Fin (r * m * p) → K := finFlatten (r * m) p M1
  have halg1 : ∀ (ij : Fin (r * m)) (l : Fin p), IsAlgOver ι (M1 ij l) :=
    finFlatten_mem (fun row => ∀ l : Fin p, IsAlgOver ι (row l)) r m M (fun i j l => halg i j l)
  have halg2 : ∀ idx : Fin (r * m * p), IsAlgOver ι (M2 idx) :=
    finFlatten_mem (IsAlgOver ι) (r * m) p M1 halg1
  obtain ⟨L, hL, hmem2⟩ := finTupleSubalg ι (r * m * p) M2 halg2
  have hmem1 : ∀ (ij : Fin (r * m)) (l : Fin p), L (M1 ij l) :=
    finFlatten_hit L (r * m) p M1 hmem2
  have hmem : ∀ i j l, L (M i j l) := by
    intro i j l
    exact finFlatten_hit (fun row => L (row l)) r m M (fun ij => hmem1 ij l) i j
  exact ⟨L, fun i j l => ⟨M i j l, hmem i j l⟩, hL, fun _ _ _ => rfl⟩

/-! ## Part 3 Proof: Right-Exactness of Base Change on Cokernels -/

private lemma modAction_smul_neg {R N : Type} [CommRing R] [AddCommGroup N]
    (act : ModAction R N) (a : R) (y : N) :
    act.smul (-a) y = -act.smul a y := by
  have h := act.add_smul a (-a) y
  rw [add_neg_cancel, act.zero_smul] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma modAction_smul_sub {R N : Type} [CommRing R] [AddCommGroup N]
    (act : ModAction R N) (a b : R) (y : N) :
    act.smul (a - b) y = act.smul a y - act.smul b y := by
  rw [sub_eq_add_neg, act.add_smul, modAction_smul_neg, sub_eq_add_neg]

private lemma finSum_addGroup_congr {N : Type} [AddCommGroup N] :
    ∀ (n : Nat) (f g : Fin n → N), (∀ i, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      dsimp only [finSum]
      rw [finSum_addGroup_congr n _ _ (fun i => h _), h _]

private lemma finSum_addGroup_zero {N : Type} [AddCommGroup N] :
    ∀ (n : Nat) (f : Fin n → N), (∀ i, f i = 0) → finSum n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
      dsimp only [finSum]
      rw [finSum_addGroup_zero n _ (fun i => h _), h _, add_zero]

private lemma finSum_addGroup_add {N : Type} [AddCommGroup N] :
    ∀ (n : Nat) (f g : Fin n → N),
      finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => (add_zero 0).symm
  | n + 1, f, g => by
      dsimp only [finSum]
      rw [finSum_addGroup_add n]
      rw [add_assoc, add_assoc]
      congr 1
      rw [← add_assoc, ← add_assoc]
      congr 1
      exact add_comm _ _

private lemma finSum_addGroup_sub {N : Type} [AddCommGroup N] :
    ∀ (n : Nat) (f g : Fin n → N),
      finSum n (fun i => f i - g i) = finSum n f - finSum n g
  | 0, _, _ => (sub_zero 0).symm
  | n + 1, f, g => by
      dsimp only [finSum]
      rw [finSum_addGroup_sub n]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      rw [add_assoc, add_assoc]
      congr 1
      rw [← add_assoc, ← add_assoc]
      congr 1
      exact add_comm _ _

private lemma finSum_addGroup_swap {N : Type} [AddCommGroup N] :
    ∀ (n₁ n₂ : Nat) (f : Fin n₁ → Fin n₂ → N),
      finSum n₁ (fun i => finSum n₂ (fun j => f i j)) =
      finSum n₂ (fun j => finSum n₁ (fun i => f i j))
  | 0, n₂, _ => by
      dsimp only [finSum]
      symm
      exact finSum_addGroup_zero n₂ _ (fun _ => rfl)
  | n₁ + 1, n₂, f => by
      dsimp only [finSum]
      rw [finSum_addGroup_swap n₁ n₂, ← finSum_addGroup_add]

private lemma modAction_smul_finSum {R N : Type} [CommRing R] [AddCommGroup N]
    (act : ModAction R N) (a : R) :
    ∀ (n : Nat) (f : Fin n → N),
      act.smul a (finSum n f) = finSum n (fun i => act.smul a (f i))
  | 0, _ => act.smul_zero a
  | n + 1, f => by
      dsimp only [finSum]
      rw [act.smul_add, modAction_smul_finSum act a n]

private lemma modAction_finSum_smul {R N : Type} [CommRing R] [AddCommGroup N]
    (act : ModAction R N) (y : N) :
    ∀ (n : Nat) (f : Fin n → R),
      act.smul (finSum n f) y = finSum n (fun i => act.smul (f i) y)
  | 0, _ => act.zero_smul y
  | n + 1, f => by
      dsimp only [finSum]
      rw [act.add_smul, modAction_finSum_smul act y n]

private def stdBasis {R : Type} [CommRing R] {r : Nat} (i : Fin r) : Fin r → R :=
  fun k => if k = i then 1 else 0

private lemma cokerHom_map_zero {R N : Type} [CommRing R] [AddCommGroup N]
    {act : ModAction R N} {r m : Nat} {M : Fin r → Fin m → R}
    (f : CokerHom act M) : f.toFun (cokerMk M (fun _ => 0)) = 0 := by
  have h : cokerSmul (0 : R) (cokerMk M (fun _ => 0)) = cokerMk M (fun _ => 0) := by
    apply Quotient.sound
    refine ⟨fun _ => 0, fun _ => ?_⟩
    rw [finSum_zero m _ (fun _ => mul_zero _)]
    ring
  rw [← h, f.map_smul, act.zero_smul]

private lemma cokerHom_eval {R N : Type} [CommRing R] [AddCommGroup N]
    {act : ModAction R N} {r m : Nat} {M : Fin r → Fin m → R}
    (f : CokerHom act M) (v : Fin r → R) :
    f.toFun (cokerMk M v) = finSum r (fun i => act.smul (v i) (f.toFun (cokerMk M (stdBasis i)))) := by
  have haux : ∀ (k : Nat) (hk : k ≤ r),
      f.toFun (cokerMk M (fun j => if j.1 < k then v j else 0)) =
      finSum k (fun i => act.smul (v ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
        (f.toFun (cokerMk M (stdBasis ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      dsimp only [finSum]
      have hz : (fun j : Fin r => if j.1 < 0 then v j else 0) = (fun _ => 0) := by
        funext j; simp
      rw [hz]
      exact cokerHom_map_zero f
    | succ k ih =>
      intro hk
      let idx : Fin r := ⟨k, hk⟩
      have hsplit : cokerMk M (fun j => if j.1 < k + 1 then v j else 0) =
          cokerAdd (cokerMk M (fun j => if j.1 < k then v j else 0))
                   (cokerSmul (v idx) (cokerMk M (stdBasis idx))) := by
        apply Quotient.sound
        refine ⟨fun _ => 0, fun j => ?_⟩
        rw [finSum_zero m _ (fun _ => mul_zero _)]
        dsimp only [stdBasis, idx]
        by_cases h1 : j.1 < k
        · have h2 : j.1 < k + 1 := Nat.lt_succ_of_lt h1
          have hne : j ≠ ⟨k, hk⟩ := by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          simp [h1, h2, hne]
        · by_cases h2 : j.1 = k
          · have hlt : j.1 < k + 1 := by omega
            have heq : j = ⟨k, hk⟩ := Fin.ext h2
            rw [if_pos hlt, if_neg h1, if_pos heq, heq]
            ring
          · have hnot : ¬ (j.1 < k + 1) := by omega
            have hne : j ≠ ⟨k, hk⟩ := by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; exact h2 hv
            simp [h1, hnot, hne]
      rw [hsplit, f.map_add, f.map_smul, ih (Nat.le_of_succ_le hk)]
      rfl
  have hfull : (fun j : Fin r => if j.1 < r then v j else 0) = v := by
    funext j; simp [j.2]
  have h := haux r (Nat.le_refl r)
  rw [hfull] at h
  exact h

private lemma cokerHom_col_zero {R N : Type} [CommRing R] [AddCommGroup N]
    {act : ModAction R N} {r m : Nat} {M : Fin r → Fin m → R}
    (f : CokerHom act M) (j : Fin m) :
    finSum r (fun i => act.smul (M i j) (f.toFun (cokerMk M (stdBasis i)))) = 0 := by
  rw [← cokerHom_eval f (fun i => M i j)]
  have hrel : cokerMk M (fun i => M i j) = cokerMk M (fun _ => 0) := by
    apply Quotient.sound
    refine ⟨fun t => if t = j then 1 else 0, fun i => ?_⟩
    rw [sub_zero]
    symm
    apply finSum_single m j (M i j)
    intro t
    by_cases ht : t = j
    · subst ht; simp
    · simp [ht]
  rw [hrel]
  exact cokerHom_map_zero f

private theorem part3_proof : Part3 := by
  intro R_L R_K N _ _ _ φ act r m M_L M_K f
  let y : Fin r → N := fun i => f.toFun (cokerMk M_L (stdBasis i))
  have hy_col : ∀ j : Fin m, finSum r (fun i => act.smul (M_K i j) (y i)) = 0 :=
    fun j => cokerHom_col_zero f j
  let gFun : Coker R_K r m M_K → N :=
    Quotient.lift (fun v => finSum r (fun i => act.smul (v i) (y i))) (by
      intro v w ⟨u, hu⟩
      apply sub_eq_zero.mp
      rw [← finSum_addGroup_sub]
      have h1 : finSum r (fun i => act.smul (v i) (y i) - act.smul (w i) (y i)) =
          finSum r (fun i => finSum m (fun j => act.smul (u j) (act.smul (M_K i j) (y i)))) := by
        apply finSum_addGroup_congr
        intro i
        rw [← modAction_smul_sub, hu i, modAction_finSum_smul]
        apply finSum_addGroup_congr
        intro j
        rw [mul_comm, act.mul_smul]
      rw [h1, finSum_addGroup_swap]
      apply finSum_addGroup_zero
      intro j
      rw [← modAction_smul_finSum, hy_col j, act.smul_zero])
  let g : CokerHom act M_K :=
    { toFun := gFun
      map_add := fun x₁ x₂ => Quotient.inductionOn₂ x₁ x₂ (fun v w => by
        dsimp only [gFun, cokerAdd, cokerMk]
        change finSum r (fun i => act.smul (v i + w i) (y i)) =
               finSum r (fun i => act.smul (v i) (y i)) + finSum r (fun i => act.smul (w i) (y i))
        rw [← finSum_addGroup_add]
        apply finSum_addGroup_congr
        intro i
        exact act.add_smul _ _ _)
      map_smul := fun a x => Quotient.inductionOn x (fun v => by
        dsimp only [gFun, cokerSmul, cokerMk]
        change finSum r (fun i => act.smul (a * v i) (y i)) =
               act.smul a (finSum r (fun i => act.smul (v i) (y i)))
        rw [modAction_smul_finSum]
        apply finSum_addGroup_congr
        intro i
        exact act.mul_smul _ _ _) }
  refine ⟨g, ?_, ?_⟩
  · intro x
    refine Quotient.inductionOn x (fun v => ?_)
    change finSum r (fun i => act.smul (φ.toFun (v i)) (y i)) = f.toFun (cokerMk M_L v)
    exact (cokerHom_eval f v).symm
  · intro g' hg'
    cases g' with
    | mk g'Fun g'Add g'Smul =>
      dsimp only at hg'
      congr 1
      funext x
      refine Quotient.inductionOn x (fun v => ?_)
      change g'Fun (cokerMk M_K v) = gFun (cokerMk M_K v)
      have heval := cokerHom_eval (⟨g'Fun, g'Add, g'Smul⟩ : CokerHom act M_K) v
      dsimp only at heval
      rw [heval]
      change finSum r (fun i => act.smul (v i) (g'Fun (cokerMk M_K (stdBasis i)))) =
             finSum r (fun i => act.smul (v i) (y i))
      apply finSum_addGroup_congr
      intro i
      have hbasis : cokerMk M_K (stdBasis i) = baseChangeMap φ M_L (cokerMk M_L (stdBasis i)) := by
        apply Quotient.sound
        refine ⟨fun _ => 0, fun j => ?_⟩
        rw [finSum_zero m _ (fun _ => mul_zero _)]
        dsimp only [stdBasis]
        by_cases hj : j = i
        · subst hj; rw [if_pos rfl, if_pos rfl, φ.map_one, sub_self]
        · rw [if_neg hj, if_neg hj, φ.map_zero, sub_self]
      rw [hbasis, hg' (cokerMk M_L (stdBasis i))]

/-! ## Part 4 Proof: Affine-Cover Gluing and Cocycle Descent -/

private theorem part4_proof : Part4 := by
  intro k K _ _ ι N r m M g halgM halgG hid hcocycle
  let M1 : Fin (N * r) → Fin m → K := finFlatten N r M
  let M2 : Fin (N * r * m) → K := finFlatten (N * r) m M1
  let G1 : Fin (N * N) → Fin r → Fin r → K := finFlatten N N g
  let G2 : Fin (N * N * r) → Fin r → K := finFlatten (N * N) r G1
  let G3 : Fin (N * N * r * r) → K := finFlatten (N * N * r) r G2
  let allEntries : Fin (N * r * m + N * N * r * r) → K := finAppend M2 G3
  have halgAll : ∀ idx, IsAlgOver ι (allEntries idx) := by
    intro idx
    dsimp only [allEntries, finAppend]
    by_cases h : idx.1 < N * r * m
    · rw [dif_pos h]
      exact finFlatten_mem (IsAlgOver ι) (N * r) m M1
        (finFlatten_mem (fun row => ∀ j, IsAlgOver ι (row j)) N r M (fun α i j => halgM α i j)) ⟨idx.1, h⟩
    · rw [dif_neg h]
      exact finFlatten_mem (IsAlgOver ι) (N * N * r) r G2
        (finFlatten_mem (fun row => ∀ j, IsAlgOver ι (row j)) (N * N) r G1
          (finFlatten_mem (fun mat => ∀ i j, IsAlgOver ι (mat i j)) N N g (fun α β i j => halgG α β i j))) _
  obtain ⟨L, hL, hmemAll⟩ := finTupleSubalg ι _ allEntries halgAll
  have hmemM2 : ∀ idx : Fin (N * r * m), L (M2 idx) := by
    intro idx
    have h := hmemAll ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (Nat.le_add_right _ _)⟩
    dsimp only [allEntries] at h
    rw [finAppend_left] at h
    exact h
  have hmemG3 : ∀ idx : Fin (N * N * r * r), L (G3 idx) := by
    intro idx
    have h := hmemAll ⟨N * r * m + idx.1, Nat.add_lt_add_left idx.2 _⟩
    dsimp only [allEntries] at h
    rw [finAppend_right] at h
    exact h
  have hmemM : ∀ α i j, L (M α i j) := by
    intro α i j
    have h1 := finFlatten_hit L (N * r) m M1 hmemM2
    exact finFlatten_hit (fun row => L (row j)) N r M (fun αi => h1 αi j) α i
  have hmemG : ∀ α β i j, L (g α β i j) := by
    intro α β i j
    have h2 := finFlatten_hit L (N * N * r) r G2 hmemG3
    have h1 : ∀ (αβ : Fin (N * N)) (i : Fin r), L (G1 αβ i j) :=
      finFlatten_hit (fun row => L (row j)) (N * N) r G1 (fun idx => h2 idx j)
    exact finFlatten_hit (fun mat => L (mat i j)) N N g (fun αβ => h1 αβ i) α β
  refine ⟨L,
    fun α i j => ⟨M α i j, hmemM α i j⟩,
    fun α β i j => ⟨g α β i j, hmemG α β i j⟩,
    hL, fun _ _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro α i j
    exact congrFun (congrFun (hid α) i) j
  · intro α β γ i j
    exact congrFun (congrFun (hcocycle α β γ) i) j

end OMA.S_mo_279384

theorem OMA.solution : type_of% @OMA.S_mo_279384.main :=
  ⟨OMA.S_mo_279384.part1_proof,
   OMA.S_mo_279384.part2_proof,
   OMA.S_mo_279384.part3_proof,
   OMA.S_mo_279384.part4_proof⟩
