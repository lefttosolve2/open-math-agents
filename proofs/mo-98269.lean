import OMAStatements.S_mo_98269

/-!
# Link group of the trivial `n` component link

We show that `FreeGroup (Fin n)` is free for every `n`, while the Milnor quotient
`MilnorTrivial n` is free if and only if `n ≤ 1`.

For `n = 0` the quotient is trivial, and for `n = 1` the free group on one generator
is abelian so all Milnor relators vanish. For `n ≥ 2`, a homomorphism to the integer
Heisenberg group witnesses that a meridian and a conjugate of it commute without sharing
any nontrivial common integer power, contradicting the fact that in a free group any
two commuting elements with the first nontrivial share a nontrivial integer power.
-/

namespace OMA.P_mo_98269

open OMA.S_mo_98269

section ListLemmas

private lemma list_append_comm_powers_aux {β : Type*} :
    ∀ k : ℕ, ∀ X Y : List β, X.length + Y.length ≤ k → X ++ Y = Y ++ X →
      ∃ Z : List β, ∃ a b : ℕ,
        X = (List.replicate a Z).flatten ∧ Y = (List.replicate b Z).flatten
  | k, X, Y, hk, h => by
    by_cases hX : X = []
    · subst hX
      exact ⟨Y, 0, 1, by simp, by simp⟩
    · by_cases hY : Y = []
      · subst hY
        exact ⟨X, 1, 0, by simp, by simp⟩
      · have hXpos : 0 < X.length := List.length_pos_of_ne_nil hX
        have hYpos : 0 < Y.length := List.length_pos_of_ne_nil hY
        rcases k with _ | k
        · omega
        · by_cases hle : X.length ≤ Y.length
          · have htake := congrArg (List.take X.length) h
            have hXeq : X = Y.take X.length := by
              simpa [List.take_left', List.take_append_of_le_length hle] using htake
            set Y' := Y.drop X.length
            have hYeq : Y = X ++ Y' := by
              rw [hXeq, List.take_append_drop]
            have hcomm' : X ++ Y' = Y' ++ X := by
              have h1 : X ++ (X ++ Y') = X ++ (Y' ++ X) := by
                calc
                  X ++ (X ++ Y') = (X ++ X) ++ Y' := (List.append_assoc _ _ _).symm
                  _ = X ++ Y := by rw [hYeq, List.append_assoc]
                  _ = Y ++ X := h
                  _ = (X ++ Y') ++ X := by rw [hYeq]
                  _ = X ++ (Y' ++ X) := List.append_assoc _ _ _
              exact List.append_cancel_left h1
            have hlen' : X.length + Y'.length ≤ k := by
              have : Y'.length = Y.length - X.length := List.length_drop
              omega
            obtain ⟨Z, a, b, hZ1, hZ2⟩ := list_append_comm_powers_aux k X Y' hlen' hcomm'
            refine ⟨Z, a, a + b, hZ1, ?_⟩
            rw [hYeq, hZ1, hZ2, List.replicate_add, List.flatten_append]
          · have hlt : Y.length ≤ X.length := by omega
            have htake := congrArg (List.take Y.length) h.symm
            have hYeq : Y = X.take Y.length := by
              simpa [List.take_left', List.take_append_of_le_length hlt] using htake
            set X' := X.drop Y.length
            have hXeq : X = Y ++ X' := by
              rw [hYeq, List.take_append_drop]
            have hcomm' : X' ++ Y = Y ++ X' := by
              have h1 : Y ++ (X' ++ Y) = Y ++ (Y ++ X') := by
                calc
                  Y ++ (X' ++ Y) = (Y ++ X') ++ Y := (List.append_assoc _ _ _).symm
                  _ = X ++ Y := by rw [hXeq]
                  _ = Y ++ X := h
                  _ = Y ++ (Y ++ X') := by rw [hXeq]
              exact List.append_cancel_left h1
            have hlen' : X'.length + Y.length ≤ k := by
              have : X'.length = X.length - Y.length := List.length_drop
              omega
            obtain ⟨Z, a, b, hZ1, hZ2⟩ := list_append_comm_powers_aux k X' Y hlen' hcomm'
            refine ⟨Z, b + a, b, ?_, hZ2⟩
            rw [hXeq, hZ1, hZ2, List.replicate_add, List.flatten_append]

private lemma list_append_comm_powers {β : Type*} (X Y : List β) (h : X ++ Y = Y ++ X) :
    ∃ Z : List β, ∃ a b : ℕ,
      X = (List.replicate a Z).flatten ∧ Y = (List.replicate b Z).flatten :=
  list_append_comm_powers_aux (X.length + Y.length) X Y le_rfl h

end ListLemmas

section FreeGroupComm

private lemma isReduced_append_of_rel {α : Type*} {A B : List (α × Bool)}
    (hA : FreeGroup.IsReduced A) (hB : FreeGroup.IsReduced B)
    (hrel : ∀ a ∈ A.getLast?, ∀ b ∈ B.head?, a.1 = b.1 → a.2 = b.2) :
    FreeGroup.IsReduced (A ++ B) := by
  rw [FreeGroup.IsReduced, List.isChain_append]
  exact ⟨hA, hB, fun a ha b hb => hrel a ha b hb⟩

private lemma isReduced_drop_last {α : Type*} {A : List (α × Bool)} {a : α × Bool}
    (h : FreeGroup.IsReduced (A ++ [a])) : FreeGroup.IsReduced A := by
  rw [FreeGroup.IsReduced, List.isChain_append] at h
  exact h.1

private lemma isReduced_tail {α : Type*} {b : α × Bool} {B : List (α × Bool)}
    (h : FreeGroup.IsReduced (b :: B)) : FreeGroup.IsReduced B := by
  cases B with
  | nil => exact List.isChain_nil
  | cons _ _ => exact (List.isChain_cons_cons.mp h).2

private lemma reduce_append_of_isReduced_aux {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ A B : List (α × Bool), A.length ≤ n →
      FreeGroup.IsReduced A → FreeGroup.IsReduced B →
      ∃ c ≤ min A.length B.length,
        FreeGroup.reduce (A ++ B) = A.take (A.length - c) ++ B.drop c
  | n, A, B, hn, hA, hB => by
    rcases A.eq_nil_or_concat with rfl | ⟨A', a, rfl⟩
    · refine ⟨0, by simp, ?_⟩
      simpa using hB.reduce_eq
    · cases B with
      | nil =>
        refine ⟨0, by simp, ?_⟩
        rw [List.concat_eq_append] at hA
        simp [hA.reduce_eq]
      | cons b B' =>
        rw [List.concat_eq_append] at hA hn ⊢
        by_cases hcancel : a.1 = b.1 ∧ a.2 ≠ b.2
        · obtain ⟨hab1, hab2⟩ := hcancel
          have hb_eq : b = (a.1, !a.2) :=
            Prod.ext hab1.symm (by cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all)
          have hA' : FreeGroup.IsReduced A' := isReduced_drop_last hA
          have hB' : FreeGroup.IsReduced B' := isReduced_tail hB
          rcases n with _ | n
          · simp at hn
          · have hlen' : A'.length ≤ n := by
              simp only [List.length_append, List.length_cons] at hn
              omega
            obtain ⟨c', hc'min, hc'eq⟩ :=
              reduce_append_of_isReduced_aux n A' B' hlen' hA' hB'
            have hred_eq : FreeGroup.reduce ((A' ++ [a]) ++ b :: B') = FreeGroup.reduce (A' ++ B') := by
              apply FreeGroup.reduce.sound
              have hmk_ab : FreeGroup.mk [a, b] = 1 := by
                have hinv : FreeGroup.mk [b] = (FreeGroup.mk [a])⁻¹ := by
                  rw [FreeGroup.inv_mk]
                  simp [FreeGroup.invRev, hb_eq]
                have h1 : FreeGroup.mk [a] * FreeGroup.mk [b] = 1 := by
                  rw [hinv, mul_inv_cancel]
                simpa [FreeGroup.mul_mk] using h1
              have hsplit : (A' ++ [a]) ++ b :: B' = (A' ++ [a, b]) ++ B' := by
                simp [List.append_assoc]
              rw [hsplit, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hmk_ab, mul_one, FreeGroup.mul_mk]
            refine ⟨c' + 1, ?_, ?_⟩
            · simp only [List.length_append, List.length_cons]
              omega
            · rw [hred_eq, hc'eq]
              have hsub : (A' ++ [a]).length - (c' + 1) = A'.length - c' := by simp
              rw [hsub, List.take_append_of_le_length (by omega), List.drop_succ_cons]
        · have hrel : ∀ x ∈ (A' ++ [a]).getLast?, ∀ y ∈ (b :: B').head?, x.1 = y.1 → x.2 = y.2 := by
            intro x hx y hy hxy
            simp only [List.getLast?_concat, Option.mem_some_iff] at hx
            simp only [List.head?_cons, Option.mem_some_iff] at hy
            subst hx hy
            by_contra hne
            exact hcancel ⟨hxy, hne⟩
          have hred : FreeGroup.IsReduced ((A' ++ [a]) ++ b :: B') :=
            isReduced_append_of_rel hA hB hrel
          refine ⟨0, by simp, ?_⟩
          rw [Nat.sub_zero, List.drop_zero, List.take_length, hred.reduce_eq]

private lemma reduce_append_of_isReduced {α : Type*} [DecidableEq α]
    {A B : List (α × Bool)} (hA : FreeGroup.IsReduced A) (hB : FreeGroup.IsReduced B) :
    ∃ c ≤ min A.length B.length,
      FreeGroup.reduce (A ++ B) = A.take (A.length - c) ++ B.drop c :=
  reduce_append_of_isReduced_aux A.length A B le_rfl hA hB

private lemma mk_flatten_replicate {α : Type*} (Z : List (α × Bool)) (k : ℕ) :
    FreeGroup.mk (List.replicate k Z).flatten = (FreeGroup.mk Z) ^ k := by
  induction k with
  | zero => simp [FreeGroup.one_eq_mk]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, ih, pow_succ']

private lemma freeGroup_comm_pow_eq {α : Type*} [DecidableEq α]
    {u v : FreeGroup α} (hu : u ≠ 1) (huv : u * v = v * u) :
    ∃ p q : ℤ, q ≠ 0 ∧ u ^ p = v ^ q := by
  let g : FreeGroup α := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator u.toWord)
  let W : List (α × Bool) := FreeGroup.reduceCyclically u.toWord
  let u₀ : FreeGroup α := g⁻¹ * u * g
  let v₀ : FreeGroup α := g⁻¹ * v * g
  have hu₀_eq : u₀ = FreeGroup.mk W := by
    have hconj := congrArg FreeGroup.mk
      (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically u.toWord)
    rw [FreeGroup.mk_toWord, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk] at hconj
    have hu_eq : u = g * FreeGroup.mk W * g⁻¹ := hconj.symm
    dsimp [u₀]
    rw [hu_eq]
    group
  have hW_cyc : FreeGroup.IsCyclicallyReduced W :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hW_red : FreeGroup.IsReduced W := hW_cyc.isReduced
  have hu₀_toWord : u₀.toWord = W := by
    rw [hu₀_eq, FreeGroup.toWord_mk, hW_red.reduce_eq]
  have hu₀_ne : u₀ ≠ 1 := by
    intro h
    apply hu
    have h1 : g * u₀ * g⁻¹ = 1 := by rw [h]; group
    have h2 : g * u₀ * g⁻¹ = u := by dsimp [u₀]; group
    exact h2.symm.trans h1
  have hW_ne : W ≠ [] := by
    intro h
    apply hu₀_ne
    rw [← FreeGroup.toWord_eq_nil_iff, hu₀_toWord, h]
  have hW_len : 1 ≤ W.length := List.length_pos_of_ne_nil hW_ne
  have huv₀ : u₀ * v₀ = v₀ * u₀ := by
    dsimp [u₀, v₀]
    calc
      g⁻¹ * u * g * (g⁻¹ * v * g) = g⁻¹ * (u * v) * g := by group
      _ = g⁻¹ * (v * u) * g := by rw [huv]
      _ = g⁻¹ * v * g * (g⁻¹ * u * g) := by group
  have hpow_toWord : ∀ k : ℕ, (u₀ ^ k).toWord = (List.replicate k W).flatten := by
    intro k
    rw [hu₀_eq, ← mk_flatten_replicate, FreeGroup.toWord_mk,
      (hW_cyc.flatten_replicate k).isReduced.reduce_eq]
  have hWW_red : FreeGroup.IsReduced (W ++ W) := by
    have := (hW_cyc.flatten_replicate 2).isReduced
    simpa using this
  let s : ℕ := v₀.toWord.length
  let m : ℕ := s + 2
  let v₁ : FreeGroup α := v₀ * u₀ ^ m
  have hv₁_comm : u₀ * v₁ = v₁ * u₀ := by
    dsimp [v₁]
    calc
      u₀ * (v₀ * u₀ ^ m) = (u₀ * v₀) * u₀ ^ m := by group
      _ = (v₀ * u₀) * u₀ ^ m := by rw [huv₀]
      _ = v₀ * (u₀ * u₀ ^ m) := by group
      _ = v₀ * (u₀ ^ m * u₀) := by rw [← pow_succ', ← pow_succ]
      _ = v₀ * u₀ ^ m * u₀ := by group
  have hv₁_eq' : v₁ = u₀ ^ m * v₀ := by
    dsimp [v₁]
    exact (Commute.pow_right huv₀.symm m)
  obtain ⟨c₁, hc₁_le, hc₁_eq⟩ :=
    reduce_append_of_isReduced FreeGroup.isReduced_toWord (FreeGroup.isReduced_toWord (x := u₀ ^ m))
  have hv₁_end : ∃ R₁ : List (α × Bool), v₁.toWord = R₁ ++ W := by
    have h1 : v₁.toWord = FreeGroup.reduce (v₀.toWord ++ (u₀ ^ m).toWord) := by
      rw [← FreeGroup.toWord_mul]
    rw [h1, hc₁_eq, hpow_toWord m]
    have hm1 : m = (s + 1) + 1 := rfl
    have hrep : (List.replicate m W).flatten = (List.replicate (s + 1) W).flatten ++ W := by
      rw [hm1, List.replicate_succ', List.flatten_concat]
    have hc₁_s : c₁ ≤ s := le_trans hc₁_le (min_le_left _ _)
    have hlen_rep : c₁ ≤ (List.replicate (s + 1) W).flatten.length := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      nlinarith
    rw [hrep, List.drop_append_of_le_length hlen_rep]
    exact ⟨_, (List.append_assoc _ _ _).symm⟩
  obtain ⟨R₁, hR₁⟩ := hv₁_end
  have hv₁u₀_toWord : (v₁ * u₀).toWord = v₁.toWord ++ W := by
    rw [FreeGroup.toWord_mul, hu₀_toWord]
    have hred : FreeGroup.IsReduced (v₁.toWord ++ W) := by
      rw [hR₁]
      exact FreeGroup.IsReduced.append_overlap (hR₁ ▸ FreeGroup.isReduced_toWord) hWW_red hW_ne
    exact hred.reduce_eq
  obtain ⟨c₂, hc₂_le, hc₂_eq⟩ :=
    reduce_append_of_isReduced (FreeGroup.isReduced_toWord (x := u₀ ^ m)) FreeGroup.isReduced_toWord
  have hv₁_start : ∃ L₂ : List (α × Bool), v₁.toWord = W ++ L₂ := by
    have h1 : v₁.toWord = FreeGroup.reduce ((u₀ ^ m).toWord ++ v₀.toWord) := by
      rw [← FreeGroup.toWord_mul, ← hv₁_eq']
    rw [h1, hc₂_eq, hpow_toWord m]
    have hm1 : m = (s + 1) + 1 := rfl
    have hrep : (List.replicate m W).flatten = W ++ (List.replicate (s + 1) W).flatten := by
      rw [hm1, List.replicate_succ, List.flatten_cons]
    have hc₂_s : c₂ ≤ s := le_trans hc₂_le (min_le_right _ _)
    have hlen_m : (List.replicate m W).flatten.length = m * W.length := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hW_le : W.length ≤ (List.replicate m W).flatten.length - c₂ := by
      rw [hlen_m]
      have hmul : m * W.length = W.length + (s + 1) * W.length := by
        dsimp [m]; ring
      have hle_prod : s + 1 ≤ (s + 1) * W.length := Nat.le_mul_of_pos_right _ hW_len
      omega
    rw [hrep]
    have htake : List.take ((W ++ (List.replicate (s + 1) W).flatten).length - c₂)
        (W ++ (List.replicate (s + 1) W).flatten) =
        W ++ List.take ((W ++ (List.replicate (s + 1) W).flatten).length - c₂ - W.length)
          (List.replicate (s + 1) W).flatten := by
      have hW_le' : W.length ≤ (W ++ (List.replicate (s + 1) W).flatten).length - c₂ := by
        simpa [← hrep] using hW_le
      rw [List.take_append, List.take_of_length_le hW_le']
    rw [htake]
    exact ⟨_, List.append_assoc _ _ _⟩
  obtain ⟨L₂, hL₂⟩ := hv₁_start
  have hu₀v₁_toWord : (u₀ * v₁).toWord = W ++ v₁.toWord := by
    rw [FreeGroup.toWord_mul, hu₀_toWord]
    have hred : FreeGroup.IsReduced (W ++ v₁.toWord) := by
      rw [hL₂, ← List.append_assoc]
      exact FreeGroup.IsReduced.append_overlap hWW_red (hL₂ ▸ FreeGroup.isReduced_toWord) hW_ne
    exact hred.reduce_eq
  have hcomm_words : W ++ v₁.toWord = v₁.toWord ++ W := by
    rw [← hu₀v₁_toWord, ← hv₁u₀_toWord, hv₁_comm]
  obtain ⟨Z, a, b, ha, hb⟩ := list_append_comm_powers W v₁.toWord hcomm_words
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, List.replicate_zero, List.flatten_nil] at ha
    exact hW_ne ha
  have hu₀_Z : u₀ = (FreeGroup.mk Z) ^ a := by
    rw [← FreeGroup.mk_toWord (x := u₀), hu₀_toWord, ha, mk_flatten_replicate]
  have hv₁_Z : v₁ = (FreeGroup.mk Z) ^ b := by
    rw [← FreeGroup.mk_toWord (x := v₁), hb, mk_flatten_replicate]
  have hpow0 : u₀ ^ (b : ℤ) = v₁ ^ (a : ℤ) := by
    simp only [zpow_natCast, hu₀_Z, hv₁_Z, ← pow_mul, mul_comm a b]
  have hv₁_pow : v₁ ^ (a : ℤ) = v₀ ^ (a : ℤ) * u₀ ^ ((m * a : ℕ) : ℤ) := by
    simp only [zpow_natCast, v₁]
    rw [(Commute.pow_right huv₀.symm m).mul_pow a, ← pow_mul]
  have hrel0 : u₀ ^ ((b : ℤ) - ((m * a : ℕ) : ℤ)) = v₀ ^ (a : ℤ) := by
    rw [zpow_sub, hpow0, hv₁_pow, mul_inv_cancel_right]
  refine ⟨(b : ℤ) - ((m * a : ℕ) : ℤ), (a : ℤ), Int.ofNat_ne_zero.mpr ha_ne, ?_⟩
  have hconj_u : u ^ ((b : ℤ) - ((m * a : ℕ) : ℤ)) =
      g * u₀ ^ ((b : ℤ) - ((m * a : ℕ) : ℤ)) * g⁻¹ := by
    have : u = g * u₀ * g⁻¹ := by dsimp [u₀]; group
    rw [this, conj_zpow]
  have hconj_v : v ^ (a : ℤ) = g * v₀ ^ (a : ℤ) * g⁻¹ := by
    have : v = g * v₀ * g⁻¹ := by dsimp [v₀]; group
    rw [this, conj_zpow]
  rw [hconj_u, hconj_v, hrel0]

end FreeGroupComm

section Heisenberg

private structure Heis where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private lemma Heis.ext {x y : Heis} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) :
    x = y := by
  cases x; cases y; simp_all

private def heisOne : Heis := ⟨0, 0, 0⟩
private def heisMul (x y : Heis) : Heis := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
private def heisInv (x : Heis) : Heis := ⟨-x.a, -x.b, x.a * x.b - x.c⟩

private lemma heisMul_assoc (x y z : Heis) : heisMul (heisMul x y) z = heisMul x (heisMul y z) :=
  Heis.ext (by dsimp [heisMul]; ring) (by dsimp [heisMul]; ring) (by dsimp [heisMul]; ring)

private lemma heisOne_mul (x : Heis) : heisMul heisOne x = x :=
  Heis.ext (by dsimp [heisMul, heisOne]; ring) (by dsimp [heisMul, heisOne]; ring)
    (by dsimp [heisMul, heisOne]; ring)

private lemma heisMul_one (x : Heis) : heisMul x heisOne = x :=
  Heis.ext (by dsimp [heisMul, heisOne]; ring) (by dsimp [heisMul, heisOne]; ring)
    (by dsimp [heisMul, heisOne]; ring)

private lemma heisInv_mul_cancel (x : Heis) : heisMul (heisInv x) x = heisOne :=
  Heis.ext (by dsimp [heisMul, heisInv, heisOne]; ring)
    (by dsimp [heisMul, heisInv, heisOne]; ring) (by dsimp [heisMul, heisInv, heisOne]; ring)

private instance : Group Heis where
  one := heisOne
  mul := heisMul
  inv := heisInv
  mul_assoc := heisMul_assoc
  one_mul := heisOne_mul
  mul_one := heisMul_one
  inv_mul_cancel := heisInv_mul_cancel

private lemma heis_one_def : (1 : Heis) = ⟨0, 0, 0⟩ := rfl
private lemma heis_mul_def (x y : Heis) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl
private lemma heis_inv_def (x : Heis) :
    x⁻¹ = ⟨-x.a, -x.b, x.a * x.b - x.c⟩ := rfl

private lemma heis_relator (x h : Heis) :
    x * (h * x * h⁻¹) * x⁻¹ * (h * x * h⁻¹)⁻¹ = 1 := by
  simp only [heis_mul_def, heis_inv_def, heis_one_def]
  exact Heis.ext (by ring) (by ring) (by ring)

private lemma heis_zpow_b0 (d : ℤ) (k : ℤ) :
    (⟨1, 0, d⟩ : Heis) ^ k = ⟨k, 0, k * d⟩ := by
  have hnat : ∀ n : ℕ, (⟨1, 0, d⟩ : Heis) ^ n = ⟨(n : ℤ), 0, (n : ℤ) * d⟩ := by
    intro n
    induction n with
    | zero => rw [pow_zero, heis_one_def]; simp
    | succ n ih =>
      rw [pow_succ, ih, heis_mul_def]
      exact Heis.ext (by push_cast; ring) (by ring) (by push_cast; ring)
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1), heis_inv_def]
    exact Heis.ext (by simp [Int.negSucc_eq]) (by ring) (by simp [Int.negSucc_eq]; ring)

end Heisenberg

section EasyCases

private lemma isFreeGroup_milnor_zero : IsFreeGroup (MilnorTrivial 0) := by
  have hsubFG : Subsingleton (FreeGroup (Fin 0)) := by
    refine ⟨fun x y => ?_⟩
    have hx : x.toWord = [] := by
      cases hw : x.toWord with
      | nil => rfl
      | cons a _ => exact Fin.elim0 a.1
    have hy : y.toWord = [] := by
      cases hw : y.toWord with
      | nil => rfl
      | cons a _ => exact Fin.elim0 a.1
    exact FreeGroup.toWord_injective (hx.trans hy.symm)
  have hsubM : Subsingleton (MilnorTrivial 0) :=
    QuotientGroup.mk_surjective.subsingleton
  let e : MilnorTrivial 0 ≃* FreeGroup (Fin 0) :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (mul_one 1).symm }
  exact (FreeGroupBasis.ofRepr e).isFreeGroup

private lemma isFreeGroup_milnor_one : IsFreeGroup (MilnorTrivial 1) := by
  have hcomm_gen : ∀ (x : FreeGroup (Fin 1)) (i : Fin 1),
      x * FreeGroup.of i = FreeGroup.of i * x := by
    intro x i
    refine FreeGroup.induction_on x (by simp) (fun j => ?_) (fun j ih => ?_) (fun x y hx hy => ?_)
    · rw [Subsingleton.elim j i]
    · rw [Subsingleton.elim j i, inv_mul_cancel, mul_inv_cancel]
    · calc
        (x * y) * FreeGroup.of i = x * (y * FreeGroup.of i) := mul_assoc _ _ _
        _ = x * (FreeGroup.of i * y) := by rw [hy]
        _ = (x * FreeGroup.of i) * y := (mul_assoc _ _ _).symm
        _ = (FreeGroup.of i * x) * y := by rw [hx]
        _ = FreeGroup.of i * (x * y) := mul_assoc _ _ _
  have hcomm : ∀ a b : FreeGroup (Fin 1), a * b = b * a := by
    intro a b
    refine FreeGroup.induction_on b (by simp) (fun i => hcomm_gen a i) (fun i ih => ?_)
      (fun x y hx hy => ?_)
    · calc
        a * (FreeGroup.of i)⁻¹ = (FreeGroup.of i)⁻¹ * (FreeGroup.of i * a) * (FreeGroup.of i)⁻¹ := by
          group
        _ = (FreeGroup.of i)⁻¹ * (a * FreeGroup.of i) * (FreeGroup.of i)⁻¹ := by
          rw [hcomm_gen a i]
        _ = (FreeGroup.of i)⁻¹ * a := by group
    · calc
        a * (x * y) = (a * x) * y := (mul_assoc _ _ _).symm
        _ = (x * a) * y := by rw [hx]
        _ = x * (a * y) := mul_assoc _ _ _
        _ = x * (y * a) := by rw [hy]
        _ = (x * y) * a := (mul_assoc _ _ _).symm
  have hrel : ∀ r ∈ milnorRelators 1, r = 1 := by
    rintro r ⟨i, h, rfl⟩
    rw [hcomm h (FreeGroup.of i)]
    group
  have hbot : Subgroup.normalClosure (milnorRelators 1) = ⊥ := by
    rw [eq_bot_iff]
    exact Subgroup.normalClosure_le_normal fun r hr => by simp [hrel r hr]
  let e : MilnorTrivial 1 ≃* FreeGroup (Fin 1) :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  exact (FreeGroupBasis.ofRepr e).isFreeGroup

end EasyCases

theorem solution :
    (∀ n : ℕ, IsFreeGroup (FreeGroup (Fin n))) ∧
      (∀ n : ℕ, IsFreeGroup (MilnorTrivial n) ↔ n ≤ 1) := by
  refine ⟨fun _ => inferInstance, fun n => ?_⟩
  constructor
  · intro hfree
    by_contra hle
    have hn : 2 ≤ n := by omega
    let φF : FreeGroup (Fin n) →* Heis :=
      FreeGroup.lift fun i : Fin n =>
        if i.val = 0 then ⟨1, 0, 0⟩ else if i.val = 1 then ⟨0, 1, 0⟩ else ⟨0, 0, 0⟩
    have hker : Subgroup.normalClosure (milnorRelators n) ≤ φF.ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro r ⟨i, h, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [map_mul, map_inv]
      exact heis_relator (φF (FreeGroup.of i)) (φF h)
    let φ : MilnorTrivial n →* Heis := QuotientGroup.lift _ φF hker
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let x0 : MilnorTrivial n := QuotientGroup.mk (FreeGroup.of i0)
    let x1 : MilnorTrivial n := QuotientGroup.mk (FreeGroup.of i1)
    let u : MilnorTrivial n := x0
    let v : MilnorTrivial n := x1 * x0 * x1⁻¹
    have huv : u * v = v * u := by
      have hr : FreeGroup.of i0 * (FreeGroup.of i1 * FreeGroup.of i0 * (FreeGroup.of i1)⁻¹) *
          (FreeGroup.of i0)⁻¹ * (FreeGroup.of i1 * FreeGroup.of i0 * (FreeGroup.of i1)⁻¹)⁻¹ ∈
          Subgroup.normalClosure (milnorRelators n) :=
        Subgroup.subset_normalClosure ⟨i0, FreeGroup.of i1, rfl⟩
      have hq : (QuotientGroup.mk _ : MilnorTrivial n) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hr
      have hq' : u * v * u⁻¹ * v⁻¹ = 1 := by
        simpa [u, v, x0, x1, QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hq
      calc
        u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
        _ = v * u := by rw [hq', one_mul]
    have hφu : φ u = ⟨1, 0, 0⟩ := by
      dsimp [φ, φF, u, x0, i0]
      simp
    have hφv : φ v = ⟨1, 0, -1⟩ := by
      have hx0 : φ x0 = ⟨1, 0, 0⟩ := by dsimp [φ, φF, x0, i0]; simp
      have hx1 : φ x1 = ⟨0, 1, 0⟩ := by dsimp [φ, φF, x1, i1]; simp
      simp only [v, map_mul, map_inv, hx0, hx1, heis_mul_def, heis_inv_def]
      exact Heis.ext (by ring) (by ring) (by ring)
    have hu_ne : u ≠ 1 := by
      intro h
      rw [h, map_one, heis_one_def] at hφu
      have := congrArg Heis.a hφu
      dsimp at this
      omega
    have := Classical.decEq (IsFreeGroup.Generators (MilnorTrivial n))
    let e := IsFreeGroup.toFreeGroup (MilnorTrivial n)
    have heu : e u ≠ 1 := fun h => hu_ne (e.injective (h.trans (map_one e).symm))
    have heuv : e u * e v = e v * e u := by rw [← map_mul, ← map_mul, huv]
    obtain ⟨p, q, hq, hpq⟩ := freeGroup_comm_pow_eq heu heuv
    have huv_pow : u ^ p = v ^ q := by
      apply e.injective
      simpa [map_zpow] using hpq
    have hφ_pow := congrArg φ huv_pow
    rw [map_zpow, map_zpow, hφu, hφv, heis_zpow_b0 0 p, heis_zpow_b0 (-1) q] at hφ_pow
    have hca := congrArg Heis.c hφ_pow
    dsimp at hca
    omega
  · intro hn
    interval_cases n
    · exact isFreeGroup_milnor_zero
    · exact isFreeGroup_milnor_one

end OMA.P_mo_98269

theorem OMA.solution : type_of% @OMA.S_mo_98269.main := by
  exact OMA.P_mo_98269.solution
