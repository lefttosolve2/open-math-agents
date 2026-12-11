import OMAStatements.S_mo_358124

namespace OMA.S_mo_358124.Proof

open OMA.S_mo_358124

/-!
## Section 1: Basic Group Theory & Finite Quotient Helpers
-/

section GroupHelpers

variable (G : ProfiniteGrp)

lemma mul_left_cancel {a b c : G.carrier} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at h1
  exact h1

lemma mul_inv_cancel (a : G.carrier) : G.mul a (G.inv a) = G.one := by
  apply mul_left_cancel G (a := G.inv a)
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.mul_one]

lemma mul_right_cancel {a b c : G.carrier} (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, mul_inv_cancel, G.mul_one, G.mul_one] at h1
  exact h1

lemma inv_eq_of_mul_eq_one {a b : G.carrier} (h : G.mul a b = G.one) : G.inv a = b := by
  apply mul_left_cancel G (a := a)
  rw [mul_inv_cancel, h]

lemma inv_inv (a : G.carrier) : G.inv (G.inv a) = a :=
  inv_eq_of_mul_eq_one G (G.inv_mul_cancel a)

lemma inv_one : G.inv G.one = G.one :=
  inv_eq_of_mul_eq_one G (G.one_mul G.one)

lemma inv_mul (a b : G.carrier) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply inv_eq_of_mul_eq_one G
  rw [G.mul_assoc, ← G.mul_assoc b, mul_inv_cancel, G.one_mul, mul_inv_cancel]

lemma eq_of_inv_mul_eq_one {a b : G.carrier} (h : G.mul (G.inv a) b = G.one) : a = b := by
  have h1 := congrArg (G.mul a) h
  rw [← G.mul_assoc, mul_inv_cancel, G.one_mul, G.mul_one] at h1
  exact h1.symm

lemma openNormal_inv_mul_symm {N : G.carrier → Prop} (hN : G.IsOpenNormal N)
    {a b : G.carrier} (h : N (G.mul (G.inv a) b)) : N (G.mul (G.inv b) a) := by
  have h1 := G.openNormal_inv hN h
  rw [inv_mul, inv_inv] at h1
  exact h1

lemma openNormal_inv_mul_trans {N : G.carrier → Prop} (hN : G.IsOpenNormal N)
    {a b c : G.carrier} (h1 : N (G.mul (G.inv a) b)) (h2 : N (G.mul (G.inv b) c)) :
    N (G.mul (G.inv a) c) := by
  have h3 := G.openNormal_mul hN h1 h2
  rw [G.mul_assoc, ← G.mul_assoc b, mul_inv_cancel, G.one_mul] at h3
  exact h3

lemma openNormal_conj_inv {N : G.carrier → Prop} (hN : G.IsOpenNormal N)
    (g : G.carrier) {a : G.carrier} (ha : N a) :
    N (G.mul (G.inv g) (G.mul a g)) := by
  have h1 := G.openNormal_conj hN (G.inv g) ha
  rw [inv_inv, G.mul_assoc] at h1
  exact h1

lemma openNormal_mul_comm_mem {N : G.carrier → Prop} (hN : G.IsOpenNormal N)
    {a b : G.carrier} (h : N (G.mul a b)) : N (G.mul b a) := by
  have h2 := G.openNormal_conj hN (G.inv a) h
  rw [inv_inv, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at h2
  exact h2

lemma openNormal_mul_right_mem {N : G.carrier → Prop} (hN : G.IsOpenNormal N)
    {a b c : G.carrier} (h : N (G.mul (G.inv a) b)) :
    N (G.mul (G.inv (G.mul a c)) (G.mul b c)) := by
  rw [inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv a)]
  exact openNormal_conj_inv G hN c h

lemma hom_map_one {G₁ G₂ : ProfiniteGrp} (p : ProfiniteGrpHom G₁ G₂) :
    p.toFun G₁.one = G₂.one := by
  apply mul_left_cancel G₂ (a := p.toFun G₁.one)
  rw [← p.map_mul, G₁.one_mul, G₂.mul_one]

lemma hom_map_inv {G₁ G₂ : ProfiniteGrp} (p : ProfiniteGrpHom G₁ G₂) (a : G₁.carrier) :
    p.toFun (G₁.inv a) = G₂.inv (p.toFun a) := by
  symm
  apply inv_eq_of_mul_eq_one G₂
  rw [← p.map_mul, mul_inv_cancel, hom_map_one]

lemma subgroup_inv_mul_symm {H : G.carrier → Prop} (hH : IsSubgroup G H)
    {a b : G.carrier} (h : H (G.mul (G.inv a) b)) : H (G.mul (G.inv b) a) := by
  have h1 := hH.2.2 _ h
  rw [inv_mul, inv_inv] at h1
  exact h1

lemma subgroup_inv_mul_trans {H : G.carrier → Prop} (hH : IsSubgroup G H)
    {a b c : G.carrier} (h1 : H (G.mul (G.inv a) b)) (h2 : H (G.mul (G.inv b) c)) :
    H (G.mul (G.inv a) c) := by
  have h3 := hH.2.1 _ _ h1 h2
  rw [G.mul_assoc, ← G.mul_assoc b, mul_inv_cancel, G.one_mul] at h3
  exact h3

end GroupHelpers

section FiniteHelpers

lemma fin_quot_on_fin : ∀ (n : Nat) (R : Fin n → Fin n → Prop),
    (∀ i, R i i) →
    (∀ {i j}, R i j → R j i) →
    (∀ {i j k}, R i j → R j k → R i k) →
    ∃ (m : Nat) (f : Fin n → Fin m),
      Function.Surjective f ∧ ∀ i j, f i = f j ↔ R i j
  | 0, _, _, _, _ => ⟨0, id, fun x => ⟨x, rfl⟩, fun i => Fin.elim0 i⟩
  | n + 1, R, hrefl, hsymm, htrans => by
    let R' : Fin n → Fin n → Prop := fun i j => R i.castSucc j.castSucc
    obtain ⟨m, f, hsurj, hiff⟩ := fin_quot_on_fin n R'
      (fun i => hrefl i.castSucc) (fun h => hsymm h) (fun h1 h2 => htrans h1 h2)
    by_cases hlast : ∃ i : Fin n, R i.castSucc (Fin.last n)
    · obtain ⟨i₀, hi₀⟩ := hlast
      refine ⟨m, Fin.lastCases (f i₀) f, ?_, ?_⟩
      · intro y
        obtain ⟨i, rfl⟩ := hsurj y
        exact ⟨i.castSucc, Fin.lastCases_castSucc i⟩
      · intro a b
        refine Fin.lastCases ?_ ?_ a
        · refine Fin.lastCases ?_ ?_ b
          · simp [hrefl]
          · intro j
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hiff]
            exact ⟨fun h => htrans (hsymm hi₀) h, fun h => htrans hi₀ h⟩
        · intro i
          refine Fin.lastCases ?_ ?_ b
          · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hiff]
            exact ⟨fun h => htrans h hi₀, fun h => htrans h (hsymm hi₀)⟩
          · intro j
            simp only [Fin.lastCases_castSucc]
            exact hiff i j
    · refine ⟨m + 1, Fin.lastCases (Fin.last m) (fun i => (f i).castSucc), ?_, ?_⟩
      · intro y
        refine Fin.lastCases ?_ ?_ y
        · exact ⟨Fin.last n, Fin.lastCases_last⟩
        · intro j
          obtain ⟨i, rfl⟩ := hsurj j
          exact ⟨i.castSucc, Fin.lastCases_castSucc i⟩
      · intro a b
        refine Fin.lastCases ?_ ?_ a
        · refine Fin.lastCases ?_ ?_ b
          · simp [hrefl]
          · intro j
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
            constructor
            · intro h
              exact False.elim (Nat.ne_of_lt (f j).isLt (congrArg Fin.val h.symm))
            · intro h
              exact False.elim (hlast ⟨j, hsymm h⟩)
        · intro i
          refine Fin.lastCases ?_ ?_ b
          · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
            constructor
            · intro h
              exact False.elim (Nat.ne_of_lt (f i).isLt (congrArg Fin.val h))
            · intro h
              exact False.elim (hlast ⟨i, h⟩)
          · intro j
            simp only [Fin.lastCases_castSucc, Fin.castSucc_inj]
            exact hiff i j

lemma fin_quot_of_surj_fin {α : Type} {n : Nat} (q : α → Fin n) (hq : Function.Surjective q)
    (S : α → α → Prop)
    (hS_refl : ∀ a, S a a)
    (hS_symm : ∀ {a b}, S a b → S b a)
    (hS_trans : ∀ {a b c}, S a b → S b c → S a c)
    (hcoarse : ∀ a b, q a = q b → S a b) :
    ∃ (m : Nat) (q' : α → Fin m),
      Function.Surjective q' ∧ ∀ a b, q' a = q' b ↔ S a b := by
  let sec : Fin n → α := fun i => Classical.choose (hq i)
  have hsec : ∀ i, q (sec i) = i := fun i => Classical.choose_spec (hq i)
  let R : Fin n → Fin n → Prop := fun i j => S (sec i) (sec j)
  obtain ⟨m, f, hf_surj, hf_iff⟩ := fin_quot_on_fin n R
    (fun i => hS_refl _) (fun h => hS_symm h) (fun h1 h2 => hS_trans h1 h2)
  refine ⟨m, fun a => f (q a), fun y => ?_, fun a b => ?_⟩
  · obtain ⟨i, rfl⟩ := hf_surj y
    exact ⟨sec i, by dsimp only; rw [hsec]⟩
  · rw [hf_iff]
    have ha : S a (sec (q a)) := hcoarse a (sec (q a)) (hsec (q a)).symm
    have hb : S b (sec (q b)) := hcoarse b (sec (q b)) (hsec (q b)).symm
    exact ⟨fun h => hS_trans ha (hS_trans h (hS_symm hb)),
           fun h => hS_trans (hS_symm ha) (hS_trans h hb)⟩

lemma fin_directed_inter {n : Nat} {ι : Type} [Nonempty ι]
    (P : ι → Fin n → Prop)
    (hdir : ∀ i j, ∃ k, ∀ x, P k x → P i x ∧ P j x)
    (hne : ∀ i, ∃ x, P i x) :
    ∃ x : Fin n, ∀ i, P i x := by
  by_contra h
  have hmiss : ∀ x : Fin n, ∃ i, ¬ P i x := by
    intro x
    by_contra hx
    apply h
    refine ⟨x, fun i => ?_⟩
    by_contra hni
    exact hx ⟨i, hni⟩
  have hstep : ∀ k ≤ n, ∃ i : ι, ∀ x : Fin n, x.val < k → ¬ P i x := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨Classical.arbitrary ι, fun x hx => False.elim (Nat.not_lt_zero _ hx)⟩
    | succ k ih =>
      obtain ⟨i₁, hi₁⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨i₂, hi₂⟩ := hmiss ⟨k, hk⟩
      obtain ⟨i₃, hi₃⟩ := hdir i₁ i₂
      refine ⟨i₃, fun x hx hPx => ?_⟩
      have hboth := hi₃ x hPx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
      · exact hi₁ x hlt hboth.1
      · have hxeq : x = ⟨k, hk⟩ := Fin.ext heq
        rw [hxeq] at hboth
        exact hi₂ hboth.2
  obtain ⟨i, hi⟩ := hstep n (Nat.le_refl n)
  obtain ⟨x, hx⟩ := hne i
  exact hi x x.isLt hx

lemma openRel_fin_inter {G : ProfiniteGrp} (Y : ProFinGSet G) :
    ∀ (n : Nat) (R : Fin n → Y.carrier → Y.carrier → Prop),
      (∀ i, Y.IsOpenRel (R i)) →
      Y.IsOpenRel (fun y₁ y₂ => ∀ i, R i y₁ y₂)
  | 0, R, _ => by
    have heq : (fun y₁ y₂ => ∀ i : Fin 0, R i y₁ y₂) = (fun _ _ => True) := by
      funext y₁ y₂; exact propext ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩
    rw [heq]
    exact Y.openRel_univ
  | n + 1, R, hR => by
    have hrest := openRel_fin_inter Y n (fun i => R i.castSucc) (fun i => hR i.castSucc)
    have hcomb := Y.openRel_inter hrest (hR (Fin.last n))
    have heq : (fun y₁ y₂ => (∀ i : Fin n, R i.castSucc y₁ y₂) ∧ R (Fin.last n) y₁ y₂) =
        (fun y₁ y₂ => ∀ i : Fin (n + 1), R i y₁ y₂) := by
      funext y₁ y₂
      apply propext
      constructor
      · intro ⟨h1, h2⟩ i
        exact Fin.lastCases h2 h1 i
      · intro h
        exact ⟨fun i => h i.castSucc, h (Fin.last n)⟩
    rw [← heq]
    exact hcomb

end FiniteHelpers

/-!
## Section 2: Nonempty Inverse Limit of Finite Nonempty Sets (via Zorn's Lemma)
-/

section InverseLimit

structure FinProjSys where
  Idx : Type
  le : Idx → Idx → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  directed : ∀ i j, ∃ k, le i k ∧ le j k
  size : Idx → Nat
  proj : ∀ {i j}, le i j → Fin (size j) → Fin (size i)
  proj_refl : ∀ i x, proj (le_refl i) x = x
  proj_comp : ∀ {i j k} (hij : le i j) (hjk : le j k) x,
    proj (le_trans hij hjk) x = proj hij (proj hjk x)

structure SubSys (S : FinProjSys) (A : (i : S.Idx) → Fin (S.size i) → Prop) where
  P : (i : S.Idx) → Fin (S.size i) → Prop
  sub : ∀ i x, P i x → A i x
  ne : ∀ i, ∃ x, P i x
  map : ∀ {i j} (h : S.le i j) x, P j x → P i (S.proj h x)

instance (S : FinProjSys) (A : (i : S.Idx) → Fin (S.size i) → Prop) :
    Preorder (SubSys S A) where
  le B₁ B₂ := ∀ i x, B₂.P i x → B₁.P i x
  le_refl _ _ _ h := h
  le_trans _ _ _ h12 h23 i x h3 := h12 i x (h23 i x h3)

theorem invLim_nonempty (S : FinProjSys)
    (A : (i : S.Idx) → Fin (S.size i) → Prop)
    (hA_ne : ∀ i, ∃ x, A i x)
    (hA_map : ∀ {i j} (h : S.le i j) x, A j x → A i (S.proj h x)) :
    ∃ c : (i : S.Idx) → Fin (S.size i),
      (∀ i, A i (c i)) ∧ (∀ {i j} (h : S.le i j), S.proj h (c j) = c i) := by
  let topSub : SubSys S A := ⟨A, fun _ _ h => h, hA_ne, fun h x hx => hA_map h x hx⟩
  have : Nonempty (SubSys S A) := ⟨topSub⟩
  have hchain : ∀ c : Set (SubSys S A),
      IsChain (fun x1 x2 : SubSys S A => x1 ≤ x2) c → c.Nonempty → BddAbove c := by
    intro c hc hne
    obtain ⟨B₀, hB₀⟩ := hne
    have hU_ne : ∀ i, ∃ x, ∀ B ∈ c, B.P i x := by
      intro i
      have : Nonempty c := ⟨⟨B₀, hB₀⟩⟩
      have hres := fin_directed_inter (ι := c) (P := fun B x => B.1.P i x)
        (fun B₁ B₂ => by
          by_cases heq : B₁.1 = B₂.1
          · exact ⟨B₁, fun x hx => ⟨hx, heq ▸ hx⟩⟩
          · rcases hc B₁.2 B₂.2 heq with h12 | h21
            · exact ⟨B₂, fun x hx => ⟨h12 i x hx, hx⟩⟩
            · exact ⟨B₁, fun x hx => ⟨hx, h21 i x hx⟩⟩)
        (fun B => B.1.ne i)
      obtain ⟨x, hx⟩ := hres
      exact ⟨x, fun B hB => hx ⟨B, hB⟩⟩
    let U : SubSys S A :=
      { P := fun i x => ∀ B ∈ c, B.P i x
        sub := fun i x hx => B₀.sub i x (hx B₀ hB₀)
        ne := hU_ne
        map := fun h x hx B hB => B.map h x (hx B hB) }
    exact ⟨U, fun B hB i x hx => hx B hB⟩
  obtain ⟨M, hM⟩ := zorn_le_nonempty hchain
  have hsingle : ∀ i₀ x₁ x₂, M.P i₀ x₁ → M.P i₀ x₂ → x₁ = x₂ := by
    intro i₀ x₁ x₂ hx₁ hx₂
    let J := { j : S.Idx // S.le i₀ j }
    have : Nonempty J := ⟨⟨i₀, S.le_refl i₀⟩⟩
    have hex : ∃ x₀ : Fin (S.size i₀), ∀ j : J, ∃ y, M.P j.1 y ∧ S.proj j.2 y = x₀ := by
      apply fin_directed_inter (ι := J)
        (P := fun j x => ∃ y, M.P j.1 y ∧ S.proj j.2 y = x)
      · intro j₁ j₂
        obtain ⟨k, hk1, hk2⟩ := S.directed j₁.1 j₂.1
        refine ⟨⟨k, S.le_trans j₁.2 hk1⟩, fun x ⟨z, hz, hzx⟩ => ?_⟩
        refine ⟨⟨S.proj hk1 z, M.map hk1 z hz, ?_⟩, ⟨S.proj hk2 z, M.map hk2 z hz, ?_⟩⟩
        · rw [← S.proj_comp j₁.2 hk1 z]
          exact hzx
        · rw [← S.proj_comp j₂.2 hk2 z]
          exact hzx
      · intro j
        obtain ⟨y, hy⟩ := M.ne j.1
        exact ⟨S.proj j.2 y, y, hy, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hex
    let N : SubSys S A :=
      { P := fun j y => M.P j y ∧ ∀ h : S.le i₀ j, S.proj h y = x₀
        sub := fun j y hy => M.sub j y hy.1
        ne := fun j => by
          obtain ⟨k, hk1, hk2⟩ := S.directed i₀ j
          obtain ⟨z, hzM, hzx⟩ := hx₀ ⟨k, hk1⟩
          refine ⟨S.proj hk2 z, M.map hk2 z hzM, fun hij => ?_⟩
          rw [← S.proj_comp hij hk2 z]
          exact hzx
        map := fun hjk y hy =>
          ⟨M.map hjk y hy.1, fun hij => by
            rw [← S.proj_comp hij hjk y]
            exact hy.2 (S.le_trans hij hjk)⟩ }
    have hMN : M ≤ N := fun j y hy => hy.1
    have hNM : N ≤ M := hM hMN
    have h1 : x₁ = x₀ := by
      have hN1 := hNM i₀ x₁ hx₁
      have h' := hN1.2 (S.le_refl i₀)
      rw [S.proj_refl] at h'
      exact h'
    have h2 : x₂ = x₀ := by
      have hN2 := hNM i₀ x₂ hx₂
      have h' := hN2.2 (S.le_refl i₀)
      rw [S.proj_refl] at h'
      exact h'
    exact h1.trans h2.symm
  let c : (i : S.Idx) → Fin (S.size i) := fun i => Classical.choose (M.ne i)
  have hcM : ∀ i, M.P i (c i) := fun i => Classical.choose_spec (M.ne i)
  refine ⟨c, fun i => M.sub i (c i) (hcM i), fun {i j} hij => ?_⟩
  exact hsingle i (S.proj hij (c j)) (c i) (M.map hij (c j) (hcM j)) (hcM i)

end InverseLimit

/-!
## Section 3: Part 1 — Discrete G-Sets & Concrete Profinite Group prod_N (Z/2Z)
-/

section Part1

theorem part1_discrete_stab_open (G : ProfiniteGrp) (D : DiscreteGSet G) (y : D.carrier) :
    IsOpenSubgroup G (fun g => D.act g y = y) := by
  refine ⟨⟨D.act_one y, ?_, ?_⟩, ?_⟩
  · intro a b ha hb
    rw [D.act_mul, hb, ha]
  · intro a ha
    have h1 := congrArg (D.act (G.inv a)) ha
    rw [← D.act_mul, G.inv_mul_cancel, D.act_one] at h1
    exact h1.symm
  · obtain ⟨N, hN, hNact⟩ := D.continuous y
    exact ⟨N, hN, hNact⟩

def cantorMul (a b : Nat → Bool) : Nat → Bool := fun n => xor (a n) (b n)

def cantorCyl (k : Nat) : (Nat → Bool) → Prop := fun f => ∀ i < k, f i = false

def cantorIsOpenNormal (N : (Nat → Bool) → Prop) : Prop :=
  N (fun _ => false) ∧
  (∀ a b, N a → N b → N (cantorMul a b)) ∧
  ∃ k : Nat, ∀ f, cantorCyl k f → N f

lemma cantor_cyl_open (k : Nat) : cantorIsOpenNormal (cantorCyl k) := by
  refine ⟨fun _ _ => rfl, fun a b ha hb i hi => ?_, ⟨k, fun _ h => h⟩⟩
  simp [cantorMul, ha i hi, hb i hi]

def cantorEncode : (k : Nat) → (Nat → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, f =>
    let rest := cantorEncode k f
    let bit := if f k then 1 else 0
    ⟨rest.val * 2 + bit, by
      have hrest := rest.isLt
      have hbit : bit < 2 := by simp only [bit]; split <;> decide
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega⟩

lemma cantorEncode_surj : ∀ k, Function.Surjective (cantorEncode k)
  | 0 => fun y => ⟨fun _ => false, Fin.ext (by omega)⟩
  | k + 1 => fun y => by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    let q : Fin (2 ^ k) := ⟨y.val / 2, by have := y.isLt; omega⟩
    obtain ⟨f, hf⟩ := cantorEncode_surj k q
    let f' : Nat → Bool := fun i => if i = k then decide (y.val % 2 = 1) else f i
    have hagree : ∀ m ≤ k, cantorEncode m f' = cantorEncode m f := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have hlt : m < k := hm
        have hne : m ≠ k := Nat.ne_of_lt hlt
        apply Fin.ext
        simp only [cantorEncode, ih (Nat.le_of_succ_le hm), f', hne, ite_false]
    refine ⟨f', Fin.ext ?_⟩
    have hrest : (cantorEncode k f').val = y.val / 2 := by
      rw [hagree k (Nat.le_refl k), hf]
    simp only [cantorEncode, hrest, f', ite_true]
    by_cases hmod : y.val % 2 = 1
    · simp only [hmod, decide_true, ite_true]; omega
    · simp only [hmod, decide_false, Bool.false_eq_true, ite_false]; omega

lemma cantorEncode_eq_iff : ∀ k (a b : Nat → Bool),
    cantorEncode k a = cantorEncode k b ↔ ∀ i < k, a i = b i
  | 0, _, _ => ⟨fun _ _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ => rfl⟩
  | k + 1, a, b => by
    constructor
    · intro h i hi
      have hval : (cantorEncode k a).val * 2 + (if a k then 1 else 0) =
          (cantorEncode k b).val * 2 + (if b k then 1 else 0) := congrArg Fin.val h
      have hk_eq : a k = b k := by
        cases hak : a k <;> cases hbk : b k <;> simp [hak, hbk] at hval ⊢ <;> omega
      have hrest_eq : cantorEncode k a = cantorEncode k b := by
        apply Fin.ext
        rw [hk_eq] at hval
        omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (cantorEncode_eq_iff k a b).mp hrest_eq i hlt
      · rw [heq]; exact hk_eq
    · intro h
      have hrest := (cantorEncode_eq_iff k a b).mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hk := h k (Nat.lt_succ_self k)
      apply Fin.ext
      simp only [cantorEncode, hrest, hk]

def cantorProfiniteGrp : ProfiniteGrp where
  carrier := Nat → Bool
  one := fun _ => false
  mul := cantorMul
  inv := id
  mul_assoc := fun a b c => funext fun n => by
    simp only [cantorMul]
    cases a n <;> cases b n <;> cases c n <;> rfl
  one_mul := fun a => funext fun n => by
    simp only [cantorMul]
    cases a n <;> rfl
  mul_one := fun a => funext fun n => by
    simp only [cantorMul]
    cases a n <;> rfl
  inv_mul_cancel := fun a => funext fun n => by
    simp only [cantorMul, id]
    cases a n <;> rfl
  IsOpenNormal := cantorIsOpenNormal
  openNormal_one := fun {_} hN => hN.1
  openNormal_mul := fun {_} hN {_ _} ha hb => hN.2.1 _ _ ha hb
  openNormal_inv := fun {_} _ {_} ha => ha
  openNormal_conj := fun {_} _ g {a} ha => by
    have heq : cantorMul (cantorMul g a) g = a := funext fun n => by
      simp only [cantorMul]
      cases g n <;> cases a n <;> rfl
    dsimp only [id]
    rw [heq]
    exact ha
  openNormal_finIndex := fun {N} hN => by
    obtain ⟨k, hk⟩ := hN.2.2
    apply fin_quot_of_surj_fin (cantorEncode k) (cantorEncode_surj k)
      (fun a b => N (cantorMul a b))
    · intro a
      have heq : cantorMul a a = fun _ => false := funext fun n => by
        simp only [cantorMul]; cases a n <;> rfl
      rw [heq]; exact hN.1
    · intro a b hab
      have heq : cantorMul b a = cantorMul a b := funext fun n => by
        simp only [cantorMul]; cases a n <;> cases b n <;> rfl
      rw [heq]; exact hab
    · intro a b c hab hbc
      have heq : cantorMul a c = cantorMul (cantorMul a b) (cantorMul b c) := funext fun n => by
        simp only [cantorMul]; cases a n <;> cases b n <;> cases c n <;> rfl
      rw [heq]; exact hN.2.1 _ _ hab hbc
    · intro a b hq
      have hbits := (cantorEncode_eq_iff k a b).mp hq
      apply hk
      intro i hi
      simp only [cantorMul, hbits i hi]
      cases b i <;> rfl
  openNormal_univ := ⟨trivial, fun _ _ _ _ => trivial, ⟨0, fun _ _ => trivial⟩⟩
  openNormal_inter := fun {N₁ N₂} h₁ h₂ => by
    obtain ⟨k₁, hk₁⟩ := h₁.2.2
    obtain ⟨k₂, hk₂⟩ := h₂.2.2
    refine ⟨⟨h₁.1, h₂.1⟩, fun a b ha hb => ⟨h₁.2.1 _ _ ha.1 hb.1, h₂.2.1 _ _ ha.2 hb.2⟩,
      ⟨max k₁ k₂, fun f hf => ⟨hk₁ f (fun i hi => hf i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
        hk₂ f (fun i hi => hf i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))⟩⟩⟩
  openNormal_superset := fun hN hsub h1 hmul _ _ => by
    obtain ⟨k, hk⟩ := hN.2.2
    exact ⟨h1, fun a b ha hb => hmul ha hb, ⟨k, fun f hf => hsub f (hk f hf)⟩⟩
  separated := fun g hg => funext fun n => by
    have h1 := hg (cantorCyl (n + 1)) (cantor_cyl_open (n + 1))
    exact h1 n (Nat.lt_succ_self n)
  complete := fun f hcompat => by
    let g : Nat → Bool := fun n => f (cantorCyl (n + 1)) (cantor_cyl_open (n + 1)) n
    refine ⟨g, fun N hN => ?_⟩
    obtain ⟨k, hk⟩ := hN.2.2
    have hc1 : N (cantorMul (f (cantorCyl k) (cantor_cyl_open k)) (f N hN)) :=
      hcompat (cantorCyl k) (cantor_cyl_open k) N hN hk
    have hc2 : cantorCyl k (cantorMul g (f (cantorCyl k) (cantor_cyl_open k))) := by
      intro i hi
      have hsub : ∀ x, cantorCyl k x → cantorCyl (i + 1) x := fun x hx j hj =>
        hx j (Nat.lt_of_lt_of_le hj hi)
      have hci := hcompat (cantorCyl k) (cantor_cyl_open k)
        (cantorCyl (i + 1)) (cantor_cyl_open (i + 1)) hsub i (Nat.lt_succ_self i)
      simp only [cantorMul, id] at hci ⊢
      have hgi : g i = f (cantorCyl (i + 1)) (cantor_cyl_open (i + 1)) i := rfl
      rw [hgi]
      cases hf1 : f (cantorCyl k) (cantor_cyl_open k) i <;>
        cases hf2 : f (cantorCyl (i + 1)) (cantor_cyl_open (i + 1)) i <;>
        simp_all
    have hN2 : N (cantorMul g (f (cantorCyl k) (cantor_cyl_open k))) := hk _ hc2
    have heq : cantorMul g (f N hN) =
        cantorMul (cantorMul g (f (cantorCyl k) (cantor_cyl_open k)))
                  (cantorMul (f (cantorCyl k) (cantor_cyl_open k)) (f N hN)) := funext fun n => by
      simp only [cantorMul]
      cases g n <;> cases f (cantorCyl k) (cantor_cyl_open k) n <;> cases f N hN n <;> rfl
    dsimp only [id]
    rw [heq]
    exact hN.2.1 _ _ hN2 hc1

lemma trivial_isClosedNormal (G : ProfiniteGrp) :
    IsClosedNormalSubgroup G (fun g => g = G.one) := by
  refine ⟨⟨⟨rfl, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro a b ha hb; rw [ha, hb, G.one_mul]
  · intro a ha; rw [ha, inv_one]
  · intro g hg
    apply G.separated
    intro N hN
    obtain ⟨h, hh, hNh⟩ := hg N hN
    rw [hh, G.mul_one] at hNh
    have hinv := G.openNormal_inv hN hNh
    rw [inv_inv] at hinv
    exact hinv
  · intro g a ha
    rw [ha, G.mul_one, mul_inv_cancel]

theorem part1_cantor_counterexample :
    ∃ (G : ProfiniteGrp) (e : G.carrier ≃ (Nat → Bool)),
      e G.one = (fun _ => false) ∧
      (∀ a b n, e (G.mul a b) n = xor (e a n) (e b n)) ∧
      IsClosedNormalSubgroup G (fun g => g = G.one) ∧
      ¬ IsOpenSubgroup G (fun g => g = G.one) ∧
      (∀ (D : DiscreteGSet G) (y : D.carrier),
        (fun g => D.act g y = y) ≠ (fun g => g = G.one)) := by
  refine ⟨cantorProfiniteGrp, Equiv.refl _, rfl, fun _ _ _ => rfl,
    trivial_isClosedNormal cantorProfiniteGrp, ?_, ?_⟩
  · intro ⟨_, N, hN, hNsub⟩
    obtain ⟨k, hk⟩ := hN.2.2
    let f : Nat → Bool := fun i => decide (i = k)
    have hcyl : cantorCyl k f := fun i hi => by
      simp only [f, decide_eq_false_iff_not]
      exact Nat.ne_of_lt hi
    have hf1 : f = (fun _ => false) := hNsub f (hk f hcyl)
    have hfk := congrFun hf1 k
    simp [f] at hfk
  · intro D y heq
    have hopen := part1_discrete_stab_open cantorProfiniteGrp D y
    rw [heq] at hopen
    obtain ⟨_, N, hN, hNsub⟩ := hopen
    obtain ⟨k, hk⟩ := hN.2.2
    let f : Nat → Bool := fun i => decide (i = k)
    have hcyl : cantorCyl k f := fun i hi => by
      simp only [f, decide_eq_false_iff_not]
      exact Nat.ne_of_lt hi
    have hf1 : f = (fun _ => false) := hNsub f (hk f hcyl)
    have hfk := congrFun hf1 k
    simp [f] at hfk

end Part1

/-!
## Section 4: Part 2 — Infinite Galois Correspondence for Profinite G-Sets
-/

section Part2

noncomputable def openNormalSize (G : ProfiniteGrp) (N : G.carrier → Prop)
    (hN : G.IsOpenNormal N) : Nat :=
  Classical.choose (G.openNormal_finIndex hN)

noncomputable def openNormalQuot (G : ProfiniteGrp) (N : G.carrier → Prop)
    (hN : G.IsOpenNormal N) : G.carrier → Fin (openNormalSize G N hN) :=
  Classical.choose (Classical.choose_spec (G.openNormal_finIndex hN))

lemma openNormalQuot_surj (G : ProfiniteGrp) (N : G.carrier → Prop)
    (hN : G.IsOpenNormal N) : Function.Surjective (openNormalQuot G N hN) :=
  (Classical.choose_spec (Classical.choose_spec (G.openNormal_finIndex hN))).1

lemma openNormalQuot_iff (G : ProfiniteGrp) (N : G.carrier → Prop)
    (hN : G.IsOpenNormal N) (a b : G.carrier) :
    openNormalQuot G N hN a = openNormalQuot G N hN b ↔ N (G.mul (G.inv a) b) :=
  (Classical.choose_spec (Classical.choose_spec (G.openNormal_finIndex hN))).2 a b

noncomputable def openNormalProj (G : ProfiniteGrp)
    {N₁ N₂ : G.carrier → Prop} (h₁ : G.IsOpenNormal N₁) (h₂ : G.IsOpenNormal N₂)
    (x : Fin (openNormalSize G N₂ h₂)) : Fin (openNormalSize G N₁ h₁) :=
  openNormalQuot G N₁ h₁ (Classical.choose (openNormalQuot_surj G N₂ h₂ x))

lemma openNormalProj_eq (G : ProfiniteGrp)
    {N₁ N₂ : G.carrier → Prop} (h₁ : G.IsOpenNormal N₁) (h₂ : G.IsOpenNormal N₂)
    (hsub : ∀ g, N₂ g → N₁ g) (g : G.carrier) :
    openNormalProj G h₁ h₂ (openNormalQuot G N₂ h₂ g) = openNormalQuot G N₁ h₁ g := by
  dsimp only [openNormalProj]
  have hspec := Classical.choose_spec (openNormalQuot_surj G N₂ h₂ (openNormalQuot G N₂ h₂ g))
  have hN2 := (openNormalQuot_iff G N₂ h₂ _ g).mp hspec
  exact (openNormalQuot_iff G N₁ h₁ _ g).mpr (hsub _ hN2)

lemma openNormalProj_refl (G : ProfiniteGrp)
    {N : G.carrier → Prop} (hN : G.IsOpenNormal N) (x : Fin (openNormalSize G N hN)) :
    openNormalProj G hN hN x = x := by
  obtain ⟨g, rfl⟩ := openNormalQuot_surj G N hN x
  exact openNormalProj_eq G hN hN (fun _ h => h) g

lemma openNormalProj_comp (G : ProfiniteGrp)
    {N₁ N₂ N₃ : G.carrier → Prop}
    (h₁ : G.IsOpenNormal N₁) (h₂ : G.IsOpenNormal N₂) (h₃ : G.IsOpenNormal N₃)
    (h21 : ∀ g, N₂ g → N₁ g) (h32 : ∀ g, N₃ g → N₂ g)
    (x : Fin (openNormalSize G N₃ h₃)) :
    openNormalProj G h₁ h₃ x = openNormalProj G h₁ h₂ (openNormalProj G h₂ h₃ x) := by
  obtain ⟨g, rfl⟩ := openNormalQuot_surj G N₃ h₃ x
  rw [openNormalProj_eq G h₁ h₃ (fun _ h => h21 _ (h32 _ h)) g,
      openNormalProj_eq G h₂ h₃ h32 g,
      openNormalProj_eq G h₁ h₂ h21 g]

lemma exists_group_elem_of_approx (G : ProfiniteGrp) (Y : ProFinGSet G)
    (Phi : (Y.carrier → Y.carrier → Prop) → G.carrier → Prop)
    (hPhi_mono : ∀ R₁ R₂, (∀ a b, R₂ a b → R₁ a b) → ∀ g, Phi R₂ g → Phi R₁ g)
    (hPhi_stab : ∀ R N, G.IsOpenNormal N → Y.IsOpenRel R →
      (∀ n y, N n → R (Y.act n y) y) →
      ∀ g₁ g₂, N (G.mul (G.inv g₁) g₂) → Phi R g₁ → Phi R g₂)
    (hPhi_ne : ∀ R, Y.IsOpenRel R → ∃ g, Phi R g) :
    ∃ g : G.carrier, ∀ R, Y.IsOpenRel R → Phi R g := by
  let Idx := { p : (G.carrier → Prop) × (Y.carrier → Y.carrier → Prop) //
    G.IsOpenNormal p.1 ∧ Y.IsOpenRel p.2 ∧ ∀ n y, p.1 n → p.2 (Y.act n y) y }
  let S : FinProjSys :=
    { Idx := Idx
      le := fun i j => (∀ x, j.1.1 x → i.1.1 x) ∧ (∀ a b, j.1.2 a b → i.1.2 a b)
      le_refl := fun _ => ⟨fun _ h => h, fun _ _ h => h⟩
      le_trans := fun hij hjk =>
        ⟨fun x hx => hij.1 x (hjk.1 x hx), fun a b hab => hij.2 a b (hjk.2 a b hab)⟩
      directed := fun i j =>
        ⟨⟨(fun x => i.1.1 x ∧ j.1.1 x, fun a b => i.1.2 a b ∧ j.1.2 a b),
          G.openNormal_inter i.2.1 j.2.1, Y.openRel_inter i.2.2.1 j.2.2.1,
          fun n y hn => ⟨i.2.2.2 n y hn.1, j.2.2.2 n y hn.2⟩⟩,
          ⟨fun _ h => h.1, fun _ _ h => h.1⟩, ⟨fun _ h => h.2, fun _ _ h => h.2⟩⟩
      size := fun i => openNormalSize G i.1.1 i.2.1
      proj := fun {i j} _ x => openNormalProj G i.2.1 j.2.1 x
      proj_refl := fun i x => openNormalProj_refl G i.2.1 x
      proj_comp := fun {i j k} hij hjk x =>
        openNormalProj_comp G i.2.1 j.2.1 k.2.1 hij.1 hjk.1 x }
  let A : (i : S.Idx) → Fin (S.size i) → Prop :=
    fun i x => ∃ g, openNormalQuot G i.1.1 i.2.1 g = x ∧ Phi i.1.2 g
  have hA_ne : ∀ i : S.Idx, ∃ x, A i x := by
    intro i
    obtain ⟨g, hg⟩ := hPhi_ne i.1.2 i.2.2.1
    exact ⟨openNormalQuot G i.1.1 i.2.1 g, g, rfl, hg⟩
  have hA_map : ∀ {i j : S.Idx} (h : S.le i j) x, A j x → A i (S.proj h x) := by
    intro i j h x ⟨g, hgx, hgPhi⟩
    refine ⟨g, ?_, hPhi_mono i.1.2 j.1.2 h.2 g hgPhi⟩
    rw [← hgx]
    exact (openNormalProj_eq G i.2.1 j.2.1 h.1 g).symm
  obtain ⟨c, hcA, hcCompat⟩ := invLim_nonempty S A hA_ne hA_map
  let mkIdx : (N : G.carrier → Prop) → G.IsOpenNormal N → S.Idx := fun N hN =>
    ⟨(N, fun _ _ => True), hN, Y.openRel_univ, fun _ _ _ => trivial⟩
  let f : (N : G.carrier → Prop) → G.IsOpenNormal N → G.carrier := fun N hN =>
    Classical.choose (openNormalQuot_surj G N hN (c (mkIdx N hN)))
  have hf_q : ∀ N hN, openNormalQuot G N hN (f N hN) = c (mkIdx N hN) := fun N hN =>
    Classical.choose_spec (openNormalQuot_surj G N hN (c (mkIdx N hN)))
  have hf_compat : ∀ N₁ (h₁ : G.IsOpenNormal N₁) N₂ (h₂ : G.IsOpenNormal N₂),
      (∀ x, N₁ x → N₂ x) → N₂ (G.mul (G.inv (f N₁ h₁)) (f N₂ h₂)) := by
    intro N₁ h₁ N₂ h₂ hsub
    apply (openNormalQuot_iff G N₂ h₂ _ _).mp
    have hle : S.le (mkIdx N₂ h₂) (mkIdx N₁ h₁) := ⟨hsub, fun _ _ _ => trivial⟩
    have hproj := hcCompat hle
    dsimp only [S] at hproj
    rw [← hf_q N₁ h₁] at hproj
    rw [openNormalProj_eq G h₂ h₁ hsub (f N₁ h₁)] at hproj
    rw [hf_q N₂ h₂]
    exact hproj
  obtain ⟨g, hg⟩ := G.complete f hf_compat
  refine ⟨g, fun R hR => ?_⟩
  obtain ⟨N, hN, hNstab⟩ := Y.openRel_contAct hR
  let iR : S.Idx := ⟨(N, R), hN, hR, hNstab⟩
  have hle : S.le (mkIdx N hN) iR := ⟨fun _ h => h, fun _ _ _ => trivial⟩
  have hceq : c iR = c (mkIdx N hN) := by
    have h1 := hcCompat hle
    dsimp only [S] at h1
    rw [openNormalProj_refl G hN (c iR)] at h1
    exact h1
  obtain ⟨g', hg'q, hg'Phi⟩ := hcA iR
  have hqeq : openNormalQuot G N hN g' = openNormalQuot G N hN g := by
    rw [hg'q, hceq, ← hf_q N hN]
    exact ((openNormalQuot_iff G N hN g (f N hN)).mpr (hg N hN)).symm
  have hNg'g : N (G.mul (G.inv g') g) := (openNormalQuot_iff G N hN g' g).mp hqeq
  exact hPhi_stab R N hN hR hNstab g' g hNg'g hg'Phi

theorem part2a_connected_iff_transitive (G : ProfiniteGrp) (Y : ProFinGSet G) :
    IsConnected Y ↔ Nonempty Y.carrier ∧ ∀ y₁ y₂, ∃ g, Y.act g y₁ = y₂ := by
  constructor
  · intro ⟨hne, hconn⟩
    refine ⟨hne, fun y₁ y₂ => ?_⟩
    have hex := exists_group_elem_of_approx G Y
      (fun R g => R (Y.act g y₁) y₂)
      (fun R₁ R₂ hsub g h => hsub _ _ h)
      (fun R N _ hR hstab g₁ g₂ hN12 h1 => by
        have hstep : R (Y.act (G.mul g₁ (G.mul (G.inv g₁) g₂)) y₁) (Y.act g₁ y₁) := by
          rw [Y.act_mul]
          exact Y.openRel_equivariant hR g₁ (hstab _ y₁ hN12)
        rw [← G.mul_assoc, mul_inv_cancel, G.one_mul] at hstep
        exact Y.openRel_trans hR hstep h1)
      (fun R hR => hconn R hR y₁ y₂)
    obtain ⟨g, hg⟩ := hex
    exact ⟨g, Y.separated _ _ hg⟩
  · intro ⟨hne, htrans⟩
    refine ⟨hne, fun R hR y₁ y₂ => ?_⟩
    obtain ⟨g, hg⟩ := htrans y₁ y₂
    exact ⟨g, hg ▸ Y.openRel_refl hR y₂⟩

def CosetRel (G : ProfiniteGrp) (H : G.carrier → Prop) (a b : G.carrier) : Prop :=
  H (G.mul (G.inv a) b)

def CosetSpace (G : ProfiniteGrp) (H : G.carrier → Prop) : Type :=
  Quot (CosetRel G H)

lemma coset_eq_iff (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsSubgroup G H)
    (a b : G.carrier) :
    (Quot.mk (CosetRel G H) a : CosetSpace G H) = Quot.mk (CosetRel G H) b ↔
      H (G.mul (G.inv a) b) := by
  constructor
  · intro h
    let P : CosetSpace G H → Prop :=
      Quot.lift (fun x => H (G.mul (G.inv a) x)) (fun x y hxy => propext
        ⟨fun hax => subgroup_inv_mul_trans G hH hax hxy,
         fun hay => subgroup_inv_mul_trans G hH hay (subgroup_inv_mul_symm G hH hxy)⟩)
    have hPa : P (Quot.mk (CosetRel G H) a) := by
      dsimp only [P]
      rw [G.inv_mul_cancel]
      exact hH.1
    rw [h] at hPa
    exact hPa
  · intro h
    exact Quot.sound h

def cosetAct (G : ProfiniteGrp) (H : G.carrier → Prop)
    (g : G.carrier) : CosetSpace G H → CosetSpace G H :=
  Quot.lift (fun a => Quot.mk (CosetRel G H) (G.mul g a)) (fun a b hab => by
    apply Quot.sound
    dsimp only [CosetRel] at hab ⊢
    rw [inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv g), G.inv_mul_cancel, G.one_mul]
    exact hab)

def cosetOpenRelN (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsSubgroup G H)
    (N : G.carrier → Prop) (hN : G.IsOpenNormal N) :
    CosetSpace G H → CosetSpace G H → Prop :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => ∃ h, H h ∧ N (G.mul (G.mul (G.inv a) b) h))
      (fun b₁ b₂ hb => propext (by
        constructor
        · rintro ⟨h, hh, hN1⟩
          refine ⟨G.mul (G.mul (G.inv b₂) b₁) h,
            hH.2.1 _ _ (subgroup_inv_mul_symm G hH hb) hh, ?_⟩
          rw [← G.mul_assoc, G.mul_assoc (G.inv a), ← G.mul_assoc b₂,
              mul_inv_cancel, G.one_mul]
          exact hN1
        · rintro ⟨h, hh, hN2⟩
          refine ⟨G.mul (G.mul (G.inv b₁) b₂) h, hH.2.1 _ _ hb hh, ?_⟩
          rw [← G.mul_assoc, G.mul_assoc (G.inv a), ← G.mul_assoc b₁,
              mul_inv_cancel, G.one_mul]
          exact hN2)))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y fun b => propext (by
      constructor
      · rintro ⟨h, hh, hN1⟩
        refine ⟨G.mul h (G.mul (G.inv a₁) a₂), hH.2.1 _ _ hh ha, ?_⟩
        have hconj := openNormal_conj_inv G hN (G.mul (G.inv a₁) a₂) hN1
        have heq : G.mul (G.inv (G.mul (G.inv a₁) a₂))
            (G.mul (G.mul (G.mul (G.inv a₁) b) h) (G.mul (G.inv a₁) a₂)) =
            G.mul (G.mul (G.inv a₂) b) (G.mul h (G.mul (G.inv a₁) a₂)) := by
          rw [inv_mul, inv_inv, ← G.mul_assoc, ← G.mul_assoc, ← G.mul_assoc,
              G.mul_assoc (G.inv a₂), ← G.mul_assoc a₁, mul_inv_cancel, G.one_mul,
              G.mul_assoc, G.mul_assoc]
        rw [← heq]
        exact hconj
      · rintro ⟨h, hh, hN2⟩
        have ha' := subgroup_inv_mul_symm G hH ha
        refine ⟨G.mul h (G.mul (G.inv a₂) a₁), hH.2.1 _ _ hh ha', ?_⟩
        have hconj := openNormal_conj_inv G hN (G.mul (G.inv a₂) a₁) hN2
        have heq : G.mul (G.inv (G.mul (G.inv a₂) a₁))
            (G.mul (G.mul (G.mul (G.inv a₂) b) h) (G.mul (G.inv a₂) a₁)) =
            G.mul (G.mul (G.inv a₁) b) (G.mul h (G.mul (G.inv a₂) a₁)) := by
          rw [inv_mul, inv_inv, ← G.mul_assoc, ← G.mul_assoc, ← G.mul_assoc,
              G.mul_assoc (G.inv a₁), ← G.mul_assoc a₂, mul_inv_cancel, G.one_mul,
              G.mul_assoc, G.mul_assoc]
        rw [← heq]
        exact hconj))

lemma cosetOpenRelN_isOpen (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsSubgroup G H)
    (N : G.carrier → Prop) (hN : G.IsOpenNormal N) :
    (∀ y, cosetOpenRelN G H hH N hN y y) ∧
    (∀ {u v}, cosetOpenRelN G H hH N hN u v → cosetOpenRelN G H hH N hN v u) ∧
    (∀ {u v w}, cosetOpenRelN G H hH N hN u v →
      cosetOpenRelN G H hH N hN v w → cosetOpenRelN G H hH N hN u w) ∧
    (∀ g {u v}, cosetOpenRelN G H hH N hN u v →
      cosetOpenRelN G H hH N hN (cosetAct G H g u) (cosetAct G H g v)) ∧
    ∃ M, G.IsOpenNormal M ∧ ∀ x z, M (G.mul (G.inv x) z) →
      cosetOpenRelN G H hH N hN (Quot.mk (CosetRel G H) x) (Quot.mk (CosetRel G H) z) := by
  refine ⟨fun y => Quot.inductionOn y fun x => ⟨G.one, hH.1, by
      rw [G.inv_mul_cancel, G.one_mul]; exact G.openNormal_one hN⟩,
    ?_, ?_, ?_,
    ⟨N, hN, fun x z hxz => ⟨G.one, hH.1, by rw [G.mul_one]; exact hxz⟩⟩⟩
  · intro u v huv
    induction u using Quot.ind with | _ x =>
    induction v using Quot.ind with | _ z =>
    obtain ⟨h, hh, hNxzh⟩ := huv
    refine ⟨G.inv h, hH.2.2 h hh, ?_⟩
    have hinv := G.openNormal_inv hN hNxzh
    rw [inv_mul, inv_mul, inv_inv] at hinv
    exact openNormal_mul_comm_mem G hN hinv
  · intro u v w huv hvw
    induction u using Quot.ind with | _ x =>
    induction v using Quot.ind with | _ z =>
    induction w using Quot.ind with | _ t =>
    obtain ⟨h1, hh1, hN1⟩ := huv
    obtain ⟨h2, hh2, hN2⟩ := hvw
    refine ⟨G.mul h2 h1, hH.2.1 _ _ hh2 hh1, ?_⟩
    have h2' := G.openNormal_conj hN (G.inv h1) hN2
    rw [inv_inv] at h2'
    have hmul := G.openNormal_mul hN hN1 h2'
    have heq : G.mul (G.mul (G.mul (G.inv x) z) h1)
        (G.mul (G.mul (G.inv h1) (G.mul (G.mul (G.inv z) t) h2)) h1) =
        G.mul (G.mul (G.inv x) t) (G.mul h2 h1) := by
      rw [← G.mul_assoc (G.mul (G.mul (G.inv x) z) h1),
          ← G.mul_assoc (G.mul (G.mul (G.inv x) z) h1),
          G.mul_assoc (G.mul (G.inv x) z) h1 (G.inv h1), mul_inv_cancel, G.mul_one,
          ← G.mul_assoc (G.mul (G.inv x) z) (G.mul (G.inv z) t) h2,
          G.mul_assoc (G.inv x) z (G.mul (G.inv z) t),
          ← G.mul_assoc z (G.inv z) t, mul_inv_cancel, G.one_mul,
          G.mul_assoc]
    rw [heq] at hmul
    exact hmul
  · intro g u v huv
    induction u using Quot.ind with | _ x =>
    induction v using Quot.ind with | _ z =>
    obtain ⟨h, hh, hNh⟩ := huv
    refine ⟨h, hh, ?_⟩
    rw [inv_mul, G.mul_assoc (G.inv x), ← G.mul_assoc (G.inv g) g z, G.inv_mul_cancel, G.one_mul]
    exact hNh

def cosetProFinGSet (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H) :
    ProFinGSet G where
  carrier := CosetSpace G H
  act := cosetAct G H
  act_one := fun y => Quot.inductionOn y fun a => by
    dsimp only [cosetAct]; rw [G.one_mul]
  act_mul := fun g₁ g₂ y => Quot.inductionOn y fun a => by
    dsimp only [cosetAct]; rw [G.mul_assoc]
  IsOpenRel := fun R =>
    (∀ y, R y y) ∧
    (∀ {y₁ y₂}, R y₁ y₂ → R y₂ y₁) ∧
    (∀ {y₁ y₂ y₃}, R y₁ y₂ → R y₂ y₃ → R y₁ y₃) ∧
    (∀ g {y₁ y₂}, R y₁ y₂ → R (cosetAct G H g y₁) (cosetAct G H g y₂)) ∧
    ∃ N, G.IsOpenNormal N ∧ ∀ a b, N (G.mul (G.inv a) b) →
      R (Quot.mk (CosetRel G H) a) (Quot.mk (CosetRel G H) b)
  openRel_refl := fun hR => hR.1
  openRel_symm := fun hR => hR.2.1
  openRel_trans := fun hR => hR.2.2.1
  openRel_equivariant := fun hR => hR.2.2.2.1
  openRel_finQuot := fun {R} hR => by
    obtain ⟨hrefl, hsymm, htrans, _, N, hN, hNsub⟩ := hR
    obtain ⟨n, q, hq_surj, hq_iff⟩ := G.openNormal_finIndex hN
    obtain ⟨m, q', hq'_surj, hq'_iff⟩ := fin_quot_of_surj_fin q hq_surj
      (fun a b => R (Quot.mk (CosetRel G H) a) (Quot.mk (CosetRel G H) b))
      (fun a => hrefl _)
      (fun h => hsymm h)
      (fun h1 h2 => htrans h1 h2)
      (fun a b hab => hNsub a b ((hq_iff a b).mp hab))
    let f : CosetSpace G H → Fin m :=
      Quot.lift q' (fun a b hab => (hq'_iff a b).mpr (by
        have heq : (Quot.mk (CosetRel G H) a : CosetSpace G H) = Quot.mk (CosetRel G H) b :=
          Quot.sound hab
        rw [heq]; exact hrefl _))
    refine ⟨m, f, fun y => ?_, fun y₁ y₂ => ?_⟩
    · obtain ⟨a, rfl⟩ := hq'_surj y
      exact ⟨Quot.mk (CosetRel G H) a, rfl⟩
    · exact Quot.inductionOn y₁ fun a => Quot.inductionOn y₂ fun b => hq'_iff a b
  openRel_contAct := fun {R} hR => by
    obtain ⟨_, _, _, _, N, hN, hNsub⟩ := hR
    refine ⟨N, hN, fun g y hg => Quot.inductionOn y fun a => ?_⟩
    apply hNsub (G.mul g a) a
    rw [inv_mul, G.mul_assoc]
    exact openNormal_conj_inv G hN a (G.openNormal_inv hN hg)
  openRel_univ := ⟨fun _ => trivial, fun {_ _} _ => trivial, fun {_ _ _} _ _ => trivial,
    fun _ {_ _} _ => trivial, ⟨fun _ => True, G.openNormal_univ, fun _ _ _ => trivial⟩⟩
  openRel_inter := fun {R₁ R₂} h₁ h₂ => by
    obtain ⟨r1, s1, t1, e1, N₁, hN₁, sub1⟩ := h₁
    obtain ⟨r2, s2, t2, e2, N₂, hN₂, sub2⟩ := h₂
    exact ⟨fun y => ⟨r1 y, r2 y⟩, fun {_ _} h => ⟨s1 h.1, s2 h.2⟩,
      fun {_ _ _} h12 h23 => ⟨t1 h12.1 h23.1, t2 h12.2 h23.2⟩,
      fun g {_ _} h => ⟨e1 g h.1, e2 g h.2⟩,
      ⟨fun x => N₁ x ∧ N₂ x, G.openNormal_inter hN₁ hN₂,
        fun a b hab => ⟨sub1 a b hab.1, sub2 a b hab.2⟩⟩⟩
  openRel_superset := fun {R S} hR hsub hrefl hsymm htrans heq => by
    obtain ⟨_, _, _, _, N, hN, hNsub⟩ := hR
    exact ⟨hrefl, hsymm, htrans, heq, ⟨N, hN, fun a b hab => hsub _ _ (hNsub a b hab)⟩⟩
  separated := fun y₁ y₂ hall => by
    induction y₁ using Quot.ind with | _ a =>
    induction y₂ using Quot.ind with | _ b =>
    apply (coset_eq_iff G H hH.1 a b).mpr
    apply hH.2
    intro N hN
    have hmem := hall (cosetOpenRelN G H hH.1 N hN) (cosetOpenRelN_isOpen G H hH.1 N hN)
    obtain ⟨h, hh, hNh⟩ := hmem
    refine ⟨G.inv h, hH.1.2.2 h hh, ?_⟩
    have hinv := G.openNormal_inv hN hNh
    rw [inv_mul] at hinv
    exact openNormal_mul_comm_mem G hN hinv
  complete := fun f hcompat => by
    let Idx := { N : G.carrier → Prop // G.IsOpenNormal N }
    let S : FinProjSys :=
      { Idx := Idx
        le := fun i j => ∀ x, j.1 x → i.1 x
        le_refl := fun _ _ h => h
        le_trans := fun hij hjk x hx => hij x (hjk x hx)
        directed := fun i j =>
          ⟨⟨fun x => i.1 x ∧ j.1 x, G.openNormal_inter i.2 j.2⟩,
           fun _ h => h.1, fun _ h => h.2⟩
        size := fun i => openNormalSize G i.1 i.2
        proj := fun {i j} _ x => openNormalProj G i.2 j.2 x
        proj_refl := fun i x => openNormalProj_refl G i.2 x
        proj_comp := fun {i j k} hij hjk x =>
          openNormalProj_comp G i.2 j.2 k.2 hij hjk x }
    let A : (i : S.Idx) → Fin (S.size i) → Prop := fun i x =>
      ∃ g, openNormalQuot G i.1 i.2 g = x ∧
        cosetOpenRelN G H hH.1 i.1 i.2 (Quot.mk (CosetRel G H) g)
          (f (cosetOpenRelN G H hH.1 i.1 i.2) (cosetOpenRelN_isOpen G H hH.1 i.1 i.2))
    have hA_ne : ∀ i : S.Idx, ∃ x, A i x := by
      intro i
      generalize hz : f (cosetOpenRelN G H hH.1 i.1 i.2) (cosetOpenRelN_isOpen G H hH.1 i.1 i.2) = z
      induction z using Quot.ind with | _ a =>
      exact ⟨openNormalQuot G i.1 i.2 a, a, rfl, by
        rw [hz]; exact ⟨G.one, hH.1.1, by rw [G.inv_mul_cancel, G.one_mul]; exact G.openNormal_one i.2⟩⟩
    have hA_map : ∀ {i j : S.Idx} (h : S.le i j) x, A j x → A i (S.proj h x) := by
      intro i j h x ⟨g, hgx, hgRel⟩
      refine ⟨g, ?_, ?_⟩
      · rw [← hgx]; exact (openNormalProj_eq G i.2 j.2 h g).symm
      · have hsub : ∀ u v, cosetOpenRelN G H hH.1 j.1 j.2 u v →
            cosetOpenRelN G H hH.1 i.1 i.2 u v := by
          intro u v huv
          induction u using Quot.ind with | _ a =>
          induction v using Quot.ind with | _ b =>
          obtain ⟨hh_el, hh, hNj⟩ := huv
          exact ⟨hh_el, hh, h _ hNj⟩
        have h1 : cosetOpenRelN G H hH.1 i.1 i.2 (Quot.mk (CosetRel G H) g)
            (f (cosetOpenRelN G H hH.1 j.1 j.2) (cosetOpenRelN_isOpen G H hH.1 j.1 j.2)) :=
          hsub _ _ hgRel
        have h2 := hcompat (cosetOpenRelN G H hH.1 j.1 j.2) (cosetOpenRelN_isOpen G H hH.1 j.1 j.2)
          (cosetOpenRelN G H hH.1 i.1 i.2) (cosetOpenRelN_isOpen G H hH.1 i.1 i.2) hsub
        exact (cosetOpenRelN_isOpen G H hH.1 i.1 i.2).2.2.1 h1 h2
    obtain ⟨c, hcA, hcCompat⟩ := invLim_nonempty S A hA_ne hA_map
    let fg : (N : G.carrier → Prop) → G.IsOpenNormal N → G.carrier := fun N hN =>
      Classical.choose (openNormalQuot_surj G N hN (c ⟨N, hN⟩))
    have hfg_q : ∀ N hN, openNormalQuot G N hN (fg N hN) = c ⟨N, hN⟩ := fun N hN =>
      Classical.choose_spec (openNormalQuot_surj G N hN (c ⟨N, hN⟩))
    have hfg_compat : ∀ N₁ (h₁ : G.IsOpenNormal N₁) N₂ (h₂ : G.IsOpenNormal N₂),
        (∀ x, N₁ x → N₂ x) → N₂ (G.mul (G.inv (fg N₁ h₁)) (fg N₂ h₂)) := by
      intro N₁ h₁ N₂ h₂ hsub
      apply (openNormalQuot_iff G N₂ h₂ _ _).mp
      have hproj := hcCompat (i := ⟨N₂, h₂⟩) (j := ⟨N₁, h₁⟩) hsub
      dsimp only [S] at hproj
      rw [← hfg_q N₁ h₁] at hproj
      rw [openNormalProj_eq G h₂ h₁ hsub (fg N₁ h₁)] at hproj
      rw [hfg_q N₂ h₂]
      exact hproj
    obtain ⟨g, hg⟩ := G.complete fg hfg_compat
    refine ⟨Quot.mk (CosetRel G H) g, fun R hR => ?_⟩
    have ⟨_, _, hRtrans, _, N, hN, hNsub⟩ := hR
    have hRN_sub_R : ∀ u v, cosetOpenRelN G H hH.1 N hN u v → R u v := by
      intro u v
      refine Quot.inductionOn u fun a => Quot.inductionOn v fun b ⟨h, hh, hNabh⟩ => ?_
      have heq : (Quot.mk (CosetRel G H) (G.mul b h) : CosetSpace G H) =
          Quot.mk (CosetRel G H) b := by
        apply (coset_eq_iff G H hH.1 _ _).mpr
        rw [inv_mul, G.mul_assoc, G.inv_mul_cancel, G.mul_one]
        exact hH.1.2.2 h hh
      rw [← heq]
      apply hNsub a (G.mul b h)
      rw [← G.mul_assoc]
      exact hNabh
    obtain ⟨g', hg'q, hg'Rel⟩ := hcA ⟨N, hN⟩
    have hNgg' : N (G.mul (G.inv g) g') := by
      apply (openNormalQuot_iff G N hN g g').mp
      rw [hg'q, ← hfg_q N hN]
      exact (openNormalQuot_iff G N hN g (fg N hN)).mpr (hg N hN)
    have h1 : R (Quot.mk (CosetRel G H) g) (Quot.mk (CosetRel G H) g') := hNsub g g' hNgg'
    have h2 : R (Quot.mk (CosetRel G H) g')
        (f (cosetOpenRelN G H hH.1 N hN) (cosetOpenRelN_isOpen G H hH.1 N hN)) :=
      hRN_sub_R _ _ hg'Rel
    have h3 : R (f (cosetOpenRelN G H hH.1 N hN) (cosetOpenRelN_isOpen G H hH.1 N hN)) (f R hR) :=
      hcompat (cosetOpenRelN G H hH.1 N hN) (cosetOpenRelN_isOpen G H hH.1 N hN) R hR hRN_sub_R
    exact hRtrans h1 (hRtrans h2 h3)

theorem part2b_coset_realizes_closed (G : ProfiniteGrp) (H : G.carrier → Prop)
    (hH : IsClosedSubgroup G H) :
    ∃ (Y : ProFinGSet G) (y₀ : Y.carrier), IsConnected Y ∧ Stab G Y y₀ = H := by
  let Y := cosetProFinGSet G H hH
  let y₀ : Y.carrier := Quot.mk (CosetRel G H) G.one
  refine ⟨Y, y₀, ?_, ?_⟩
  · apply (part2a_connected_iff_transitive G Y).mpr
    refine ⟨⟨y₀⟩, fun u v => Quot.inductionOn u fun a => Quot.inductionOn v fun b => ?_⟩
    refine ⟨G.mul b (G.inv a), ?_⟩
    show Quot.mk (CosetRel G H) (G.mul (G.mul b (G.inv a)) a) = Quot.mk (CosetRel G H) b
    rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one]
  · funext g
    apply propext
    change (Quot.mk (CosetRel G H) (G.mul g G.one) : CosetSpace G H) =
      Quot.mk (CosetRel G H) G.one ↔ H g
    rw [G.mul_one, coset_eq_iff G H hH.1 g G.one, G.mul_one]
    exact ⟨fun h => by have := hH.1.2.2 _ h; rw [inv_inv] at this; exact this,
           fun h => hH.1.2.2 _ h⟩

theorem part2c_stab_closed (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier) :
    IsClosedSubgroup G (Stab G Y y₀) := by
  refine ⟨⟨Y.act_one y₀, ?_, ?_⟩, ?_⟩
  · intro a b ha hb
    dsimp only [Stab] at ha hb ⊢
    rw [Y.act_mul, hb, ha]
  · intro a ha
    dsimp only [Stab] at ha ⊢
    have h1 := congrArg (Y.act (G.inv a)) ha
    rw [← Y.act_mul, G.inv_mul_cancel, Y.act_one] at h1
    exact h1.symm
  · intro g hg
    dsimp only [Stab]
    apply Y.separated
    intro R hR
    obtain ⟨N, hN, hNstab⟩ := Y.openRel_contAct hR
    obtain ⟨h, hh, hNgh⟩ := hg N hN
    have h1 : R (Y.act (G.mul (G.inv g) h) y₀) y₀ := hNstab _ y₀ hNgh
    rw [Y.act_mul, hh] at h1
    have h2 := Y.openRel_equivariant hR g h1
    rw [← Y.act_mul, mul_inv_cancel, Y.act_one] at h2
    exact Y.openRel_symm hR h2

lemma connected_openRel_separates_cosets (G : ProfiniteGrp) (Y₁ : ProFinGSet G)
    (y₁ : Y₁.carrier) (N : G.carrier → Prop) (hN : G.IsOpenNormal N) :
    ∃ R₁, Y₁.IsOpenRel R₁ ∧
      ∀ g, R₁ (Y₁.act g y₁) y₁ → ∃ h, Stab G Y₁ y₁ h ∧ N (G.mul (G.inv g) h) := by
  let n := openNormalSize G N hN
  let q := openNormalQuot G N hN
  have hcoset : ∀ c : Fin n, ∃ Rc, Y₁.IsOpenRel Rc ∧
      ((∃ h, Stab G Y₁ y₁ h ∧ q h = c) ∨ ∀ g, q g = c → ¬ Rc (Y₁.act g y₁) y₁) := by
    intro c
    by_cases hc : ∃ h, Stab G Y₁ y₁ h ∧ q h = c
    · exact ⟨fun _ _ => True, Y₁.openRel_univ, Or.inl hc⟩
    · by_contra hno
      have hall : ∀ R, Y₁.IsOpenRel R → ∃ g, q g = c ∧ R (Y₁.act g y₁) y₁ := by
        intro R hR
        by_contra hnone
        apply hno
        refine ⟨R, hR, Or.inr fun g hqg hRg => hnone ⟨g, hqg, hRg⟩⟩
      let Idx := { p : (G.carrier → Prop) × (Y₁.carrier → Y₁.carrier → Prop) //
        G.IsOpenNormal p.1 ∧ (∀ x, p.1 x → N x) ∧
        Y₁.IsOpenRel p.2 ∧ ∀ m y, p.1 m → p.2 (Y₁.act m y) y }
      let S : FinProjSys :=
        { Idx := Idx
          le := fun i j => (∀ x, j.1.1 x → i.1.1 x) ∧ (∀ a b, j.1.2 a b → i.1.2 a b)
          le_refl := fun _ => ⟨fun _ h => h, fun _ _ h => h⟩
          le_trans := fun hij hjk =>
            ⟨fun x hx => hij.1 x (hjk.1 x hx), fun a b hab => hij.2 a b (hjk.2 a b hab)⟩
          directed := fun i j =>
            ⟨⟨(fun x => i.1.1 x ∧ j.1.1 x, fun a b => i.1.2 a b ∧ j.1.2 a b),
              G.openNormal_inter i.2.1 j.2.1, fun x hx => i.2.2.1 x hx.1,
              Y₁.openRel_inter i.2.2.2.1 j.2.2.2.1,
              fun m y hm => ⟨i.2.2.2.2 m y hm.1, j.2.2.2.2 m y hm.2⟩⟩,
              ⟨fun _ h => h.1, fun _ _ h => h.1⟩, ⟨fun _ h => h.2, fun _ _ h => h.2⟩⟩
          size := fun i => openNormalSize G i.1.1 i.2.1
          proj := fun {i j} _ x => openNormalProj G i.2.1 j.2.1 x
          proj_refl := fun i x => openNormalProj_refl G i.2.1 x
          proj_comp := fun {i j k} hij hjk x =>
            openNormalProj_comp G i.2.1 j.2.1 k.2.1 hij.1 hjk.1 x }
      let A : (i : S.Idx) → Fin (S.size i) → Prop :=
        fun i x => ∃ g, openNormalQuot G i.1.1 i.2.1 g = x ∧ q g = c ∧ i.1.2 (Y₁.act g y₁) y₁
      have hA_ne : ∀ i : S.Idx, ∃ x, A i x := by
        intro i
        obtain ⟨g, hqg, hgR⟩ := hall i.1.2 i.2.2.2.1
        exact ⟨openNormalQuot G i.1.1 i.2.1 g, g, rfl, hqg, hgR⟩
      have hA_map : ∀ {i j : S.Idx} (h : S.le i j) x, A j x → A i (S.proj h x) := by
        intro i j h x hx
        obtain ⟨g, hgx, hqg, hgR⟩ := hx
        refine ⟨g, ?_, hqg, h.2 _ _ hgR⟩
        dsimp only [S]
        rw [← hgx]
        exact (openNormalProj_eq G i.2.1 j.2.1 h.1 g).symm
      obtain ⟨cs, hcsA, hcsCompat⟩ := invLim_nonempty S A hA_ne hA_map
      let mkIdx : (M : G.carrier → Prop) → G.IsOpenNormal M → S.Idx := fun M hM =>
        ⟨(fun x => M x ∧ N x, fun _ _ => True),
          G.openNormal_inter hM hN, fun _ h => h.2, Y₁.openRel_univ, fun _ _ _ => trivial⟩
      let f : (M : G.carrier → Prop) → G.IsOpenNormal M → G.carrier := fun M hM =>
        Classical.choose (openNormalQuot_surj G _ (mkIdx M hM).2.1 (cs (mkIdx M hM)))
      have hf_q : ∀ M hM, openNormalQuot G _ (mkIdx M hM).2.1 (f M hM) = cs (mkIdx M hM) :=
        fun M hM => Classical.choose_spec (openNormalQuot_surj G _ (mkIdx M hM).2.1 (cs (mkIdx M hM)))
      have hf_compat : ∀ M₁ (h₁ : G.IsOpenNormal M₁) M₂ (h₂ : G.IsOpenNormal M₂),
          (∀ x, M₁ x → M₂ x) → M₂ (G.mul (G.inv (f M₁ h₁)) (f M₂ h₂)) := by
        intro M₁ h₁ M₂ h₂ hsub
        have hsub' : ∀ x, (M₁ x ∧ N x) → (M₂ x ∧ N x) := fun x hx => ⟨hsub x hx.1, hx.2⟩
        have hle : S.le (mkIdx M₂ h₂) (mkIdx M₁ h₁) := ⟨hsub', fun _ _ _ => trivial⟩
        have hproj := hcsCompat hle
        dsimp only [S] at hproj
        rw [← hf_q M₁ h₁] at hproj
        rw [openNormalProj_eq G (mkIdx M₂ h₂).2.1 (mkIdx M₁ h₁).2.1 hsub' (f M₁ h₁)] at hproj
        rw [← hf_q M₂ h₂] at hproj
        exact ((openNormalQuot_iff G _ (mkIdx M₂ h₂).2.1 _ _).mp hproj).1
      obtain ⟨g, hg⟩ := G.complete f hf_compat
      have hqg : q g = c := by
        obtain ⟨g', hg'q, hg'c, _⟩ := hcsA (mkIdx N hN)
        have h1 : N (G.mul (G.inv g) (f N hN)) := hg N hN
        have h2 : (N (G.mul (G.inv g') (f N hN)) ∧ N (G.mul (G.inv g') (f N hN))) :=
          (openNormalQuot_iff G _ (mkIdx N hN).2.1 g' (f N hN)).mp (hg'q.trans (hf_q N hN).symm)
        have h3 := openNormal_inv_mul_trans G hN h1 (openNormal_inv_mul_symm G hN h2.1)
        exact ((openNormalQuot_iff G N hN g g').mpr h3).trans hg'c
      have hstab_g : Stab G Y₁ y₁ g := by
        dsimp only [Stab]
        apply Y₁.separated
        intro R hR
        obtain ⟨M, hM, hMstab⟩ := Y₁.openRel_contAct hR
        let iR : S.Idx := ⟨(fun x => M x ∧ N x, R),
          G.openNormal_inter hM hN, fun _ h => h.2, hR, fun m y hm => hMstab m y hm.1⟩
        have hle : S.le (mkIdx M hM) iR := ⟨fun _ h => h, fun _ _ _ => trivial⟩
        have hceq : cs iR = cs (mkIdx M hM) := by
          have h1 := hcsCompat hle
          dsimp only [S] at h1
          rw [openNormalProj_refl G iR.2.1 (cs iR)] at h1
          exact h1
        obtain ⟨g', hg'q, _, hg'R⟩ := hcsA iR
        have hMg'f : M (G.mul (G.inv g') (f M hM)) :=
          ((openNormalQuot_iff G _ iR.2.1 g' (f M hM)).mp
            (hg'q.trans (hceq.trans (hf_q M hM).symm))).1
        have hMg'g : M (G.mul (G.inv g') g) :=
          openNormal_inv_mul_trans G hM hMg'f (openNormal_inv_mul_symm G hM (hg M hM))
        have hstep : R (Y₁.act (G.mul g' (G.mul (G.inv g') g)) y₁) (Y₁.act g' y₁) := by
          rw [Y₁.act_mul]
          exact Y₁.openRel_equivariant hR g' (hMstab _ y₁ hMg'g)
        rw [← G.mul_assoc, mul_inv_cancel, G.one_mul] at hstep
        exact Y₁.openRel_trans hR hstep hg'R
      exact hc ⟨g, hstab_g, hqg⟩
  let Rc : Fin n → Y₁.carrier → Y₁.carrier → Prop := fun c => Classical.choose (hcoset c)
  have hRc_open : ∀ c, Y₁.IsOpenRel (Rc c) := fun c => (Classical.choose_spec (hcoset c)).1
  have hRc_prop : ∀ c, (∃ h, Stab G Y₁ y₁ h ∧ q h = c) ∨
      ∀ g, q g = c → ¬ Rc c (Y₁.act g y₁) y₁ := fun c => (Classical.choose_spec (hcoset c)).2
  refine ⟨fun u v => ∀ c, Rc c u v, openRel_fin_inter Y₁ n Rc hRc_open, fun g hRg => ?_⟩
  rcases hRc_prop (q g) with ⟨h, hh, hqh⟩ | hneg
  · exact ⟨h, hh, (openNormalQuot_iff G N hN g h).mp hqh.symm⟩
  · exact False.elim (hneg g rfl (hRg (q g)))

noncomputable def mkProFinGMap_of_stab_le {G : ProfiniteGrp} {Y₁ Y₂ : ProFinGSet G}
    (y₁ : Y₁.carrier) (y₂ : Y₂.carrier)
    (hconn : IsConnected Y₁)
    (hstab : ∀ h, Stab G Y₁ y₁ h → Y₂.act h y₂ = y₂) :
    ProFinGMap Y₁ Y₂ :=
  let htrans := ((part2a_connected_iff_transitive G Y₁).mp hconn).2
  let toFun : Y₁.carrier → Y₂.carrier := fun y =>
    Y₂.act (Classical.choose (htrans y₁ y)) y₂
  have htoFun_eq : ∀ g, toFun (Y₁.act g y₁) = Y₂.act g y₂ := by
    intro g
    dsimp only [toFun]
    let g' := Classical.choose (htrans y₁ (Y₁.act g y₁))
    have hg' : Y₁.act g' y₁ = Y₁.act g y₁ := Classical.choose_spec (htrans y₁ (Y₁.act g y₁))
    have hdiff : Stab G Y₁ y₁ (G.mul (G.inv g) g') := by
      dsimp only [Stab]
      rw [Y₁.act_mul, hg', ← Y₁.act_mul, G.inv_mul_cancel, Y₁.act_one]
    have hact := hstab _ hdiff
    have h2 := congrArg (Y₂.act g) hact
    rw [← Y₂.act_mul, ← G.mul_assoc, mul_inv_cancel, G.one_mul] at h2
    exact h2
  { toFun := toFun
    map_act := fun g y => by
      obtain ⟨a, rfl⟩ := htrans y₁ y
      rw [← Y₁.act_mul, htoFun_eq, htoFun_eq, Y₂.act_mul]
    continuous := fun R₂ hR₂ => by
      obtain ⟨N, hN, hNstab⟩ := Y₂.openRel_contAct hR₂
      obtain ⟨R₁, hR₁, hR₁sep⟩ := connected_openRel_separates_cosets G Y₁ y₁ N hN
      apply Y₁.openRel_superset hR₁
      · intro u v huv
        obtain ⟨a, rfl⟩ := htrans y₁ u
        obtain ⟨b, rfl⟩ := htrans y₁ v
        have huv' : R₁ (Y₁.act (G.mul (G.inv b) a) y₁) y₁ := by
          have h1 := Y₁.openRel_equivariant hR₁ (G.inv b) huv
          rw [← Y₁.act_mul, ← Y₁.act_mul, G.inv_mul_cancel, Y₁.act_one] at h1
          exact h1
        obtain ⟨h, hh, hNh⟩ := hR₁sep _ huv'
        have hba : N (G.mul (G.mul (G.inv b) a) (G.inv h)) := by
          have h1 := G.openNormal_inv hN hNh
          rw [inv_mul, inv_inv] at h1
          exact openNormal_mul_comm_mem G hN h1
        have hstep : R₂ (Y₂.act (G.mul (G.mul (G.inv b) a) (G.inv h)) y₂) y₂ :=
          hNstab _ y₂ hba
        have hhinv : Stab G Y₁ y₁ (G.inv h) := (part2c_stab_closed G Y₁ y₁).1.2.2 h hh
        rw [Y₂.act_mul, hstab _ hhinv] at hstep
        have hstep2 := Y₂.openRel_equivariant hR₂ b hstep
        rw [← Y₂.act_mul, ← G.mul_assoc, mul_inv_cancel, G.one_mul] at hstep2
        rw [htoFun_eq a, htoFun_eq b]
        exact hstep2
      · intro y; exact Y₂.openRel_refl hR₂ _
      · intro _ _ h; exact Y₂.openRel_symm hR₂ h
      · intro _ _ _ h1 h2; exact Y₂.openRel_trans hR₂ h1 h2
      · intro g u v huv
        obtain ⟨a, rfl⟩ := htrans y₁ u
        obtain ⟨b, rfl⟩ := htrans y₁ v
        rw [← Y₁.act_mul, ← Y₁.act_mul, htoFun_eq, htoFun_eq, Y₂.act_mul, Y₂.act_mul]
        rw [htoFun_eq, htoFun_eq] at huv
        exact Y₂.openRel_equivariant hR₂ g huv }

lemma mkProFinGMap_apply_base {G : ProfiniteGrp} {Y₁ Y₂ : ProFinGSet G}
    (y₁ : Y₁.carrier) (y₂ : Y₂.carrier)
    (hconn : IsConnected Y₁)
    (hstab : ∀ h, Stab G Y₁ y₁ h → Y₂.act h y₂ = y₂) :
    (mkProFinGMap_of_stab_le y₁ y₂ hconn hstab).toFun y₁ = y₂ := by
  dsimp only [mkProFinGMap_of_stab_le]
  let htrans := ((part2a_connected_iff_transitive G Y₁).mp hconn).2
  let g' := Classical.choose (htrans y₁ y₁)
  have hg' : Y₁.act g' y₁ = y₁ := Classical.choose_spec (htrans y₁ y₁)
  exact hstab g' hg'

lemma proFinGMap_unique_on_connected {G : ProfiniteGrp} {Y₁ Y₂ : ProFinGSet G}
    (y₁ : Y₁.carrier) (hconn : IsConnected Y₁)
    (f₁ f₂ : ProFinGMap Y₁ Y₂) (heq : f₁.toFun y₁ = f₂.toFun y₁) :
    f₁.toFun = f₂.toFun := by
  have htrans := ((part2a_connected_iff_transitive G Y₁).mp hconn).2
  funext y
  obtain ⟨g, rfl⟩ := htrans y₁ y
  rw [f₁.map_act, f₂.map_act, heq]

lemma proFinGMap_eq {G : ProfiniteGrp} {Y₁ Y₂ : ProFinGSet G}
    {f₁ f₂ : ProFinGMap Y₁ Y₂} (h : f₁.toFun = f₂.toFun) : f₁ = f₂ := by
  cases f₁; cases f₂; simp only at h; subst h; rfl

theorem part2d_pointed_morphisms (G : ProfiniteGrp)
    (Y₁ Y₂ : ProFinGSet G) (y₁ : Y₁.carrier) (y₂ : Y₂.carrier)
    (h1 : IsConnected Y₁) (h2 : IsConnected Y₂) :
    ((∃ f : ProFinGMap Y₁ Y₂, f.toFun y₁ = y₂) ↔
      (∀ g, Stab G Y₁ y₁ g → Stab G Y₂ y₂ g)) ∧
    (∀ f₁ f₂ : ProFinGMap Y₁ Y₂,
      f₁.toFun y₁ = y₂ → f₂.toFun y₁ = y₂ → f₁.toFun = f₂.toFun) ∧
    (Stab G Y₁ y₁ = Stab G Y₂ y₂ →
      ∃ φ : ProFinGIso Y₁ Y₂, φ.toFun.toFun y₁ = y₂) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨f, hf⟩ g hg
    dsimp only [Stab] at hg ⊢
    rw [← hf, ← f.map_act, hg]
  · intro hsub
    exact ⟨mkProFinGMap_of_stab_le y₁ y₂ h1 hsub, mkProFinGMap_apply_base y₁ y₂ h1 hsub⟩
  · intro f₁ f₂ hf1 hf2
    exact proFinGMap_unique_on_connected y₁ h1 f₁ f₂ (hf1.trans hf2.symm)
  · intro heq
    have h12 : ∀ g, Stab G Y₁ y₁ g → Y₂.act g y₂ = y₂ := fun g hg => by
      change Stab G Y₂ y₂ g; rw [← heq]; exact hg
    have h21 : ∀ g, Stab G Y₂ y₂ g → Y₁.act g y₁ = y₁ := fun g hg => by
      change Stab G Y₁ y₁ g; rw [heq]; exact hg
    let f12 := mkProFinGMap_of_stab_le y₁ y₂ h1 h12
    let f21 := mkProFinGMap_of_stab_le y₂ y₁ h2 h21
    have hf12 : f12.toFun y₁ = y₂ := mkProFinGMap_apply_base y₁ y₂ h1 h12
    have hf21 : f21.toFun y₂ = y₁ := mkProFinGMap_apply_base y₂ y₁ h2 h21
    let id1 : ProFinGMap Y₁ Y₁ := ⟨id, fun _ _ => rfl, fun _ hR => hR⟩
    let id2 : ProFinGMap Y₂ Y₂ := ⟨id, fun _ _ => rfl, fun _ hR => hR⟩
    have hleft := proFinGMap_unique_on_connected y₁ h1 (proFinGMapComp f21 f12) id1 (by
      dsimp only [proFinGMapComp, id1, id]; rw [hf12, hf21])
    have hright := proFinGMap_unique_on_connected y₂ h2 (proFinGMapComp f12 f21) id2 (by
      dsimp only [proFinGMapComp, id2, id]; rw [hf21, hf12])
    exact ⟨⟨f12, f21, fun y => congrFun hleft y, fun y => congrFun hright y⟩, hf12⟩

theorem part2e_general_morphisms (G : ProfiniteGrp)
    (Y₁ Y₂ : ProFinGSet G) (y₁ : Y₁.carrier) (h1 : IsConnected Y₁) :
    ∃ e : ProFinGMap Y₁ Y₂ ≃
        { y : Y₂.carrier // ∀ h, Stab G Y₁ y₁ h → Y₂.act h y = y },
      ∀ f, (e f).1 = f.toFun y₁ := by
  let toFun : ProFinGMap Y₁ Y₂ →
      { y : Y₂.carrier // ∀ h, Stab G Y₁ y₁ h → Y₂.act h y = y } :=
    fun f => ⟨f.toFun y₁, fun h hh => by
      dsimp only [Stab] at hh
      rw [← f.map_act, hh]⟩
  let invFun : { y : Y₂.carrier // ∀ h, Stab G Y₁ y₁ h → Y₂.act h y = y } →
      ProFinGMap Y₁ Y₂ :=
    fun y => mkProFinGMap_of_stab_le y₁ y.1 h1 y.2
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun _ => rfl⟩
  · intro f
    apply proFinGMap_eq
    apply proFinGMap_unique_on_connected y₁ h1
    exact mkProFinGMap_apply_base y₁ (f.toFun y₁) h1 (toFun f).2
  · intro y
    apply Subtype.ext
    exact mkProFinGMap_apply_base y₁ y.1 h1 y.2

theorem part2f_finite_iff_open (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier)
    (hconn : IsConnected Y) :
    (∃ n : Nat, Nonempty (Y.carrier ≃ Fin n)) ↔ IsOpenSubgroup G (Stab G Y y₀) := by
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    have hpair : ∀ p : Fin n × Fin n, ∃ R, Y.IsOpenRel R ∧
        (p.1 ≠ p.2 → ¬ R (e.symm p.1) (e.symm p.2)) := by
      intro p
      by_cases hp : p.1 = p.2
      · exact ⟨fun _ _ => True, Y.openRel_univ, fun hne => False.elim (hne hp)⟩
      · have hne : e.symm p.1 ≠ e.symm p.2 := fun h => hp (e.symm.injective h)
        by_contra hno
        apply hne
        apply Y.separated
        intro R hR
        by_contra hnotR
        exact hno ⟨R, hR, fun _ => hnotR⟩
    let encode : Fin (n * n) → Fin n × Fin n := fun k =>
      (⟨k.val / n, Nat.div_lt_of_lt_mul k.isLt⟩,
       ⟨k.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hn => by rw [hn] at k; exact Fin.elim0 k))⟩)
    let Rp : Fin (n * n) → Y.carrier → Y.carrier → Prop :=
      fun k => Classical.choose (hpair (encode k))
    have hRp_open : ∀ k, Y.IsOpenRel (Rp k) := fun k => (Classical.choose_spec (hpair (encode k))).1
    have hRp_sep : ∀ k, (encode k).1 ≠ (encode k).2 →
        ¬ Rp k (e.symm (encode k).1) (e.symm (encode k).2) :=
      fun k => (Classical.choose_spec (hpair (encode k))).2
    have hR_open : Y.IsOpenRel (fun u v => ∀ k, Rp k u v) :=
      openRel_fin_inter Y (n * n) Rp hRp_open
    obtain ⟨N, hN, hNstab⟩ := Y.openRel_contAct hR_open
    refine ⟨(part2c_stab_closed G Y y₀).1, N, hN, fun g hg => ?_⟩
    dsimp only [Stab]
    by_contra hne
    have hene : e (Y.act g y₀) ≠ e y₀ := fun h => hne (e.injective h)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun hn => by
      have := e y₀; rw [hn] at this; exact Fin.elim0 this)
    let k : Fin (n * n) :=
      ⟨n * (e (Y.act g y₀)).val + (e y₀).val, by
        have h1 := (e (Y.act g y₀)).isLt
        have h2 := (e y₀).isLt
        calc n * (e (Y.act g y₀)).val + (e y₀).val
            < n * (e (Y.act g y₀)).val + n := Nat.add_lt_add_left h2 _
          _ = n * ((e (Y.act g y₀)).val + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ n * n := Nat.mul_le_mul_left n h1⟩
    have henc1 : (encode k).1 = e (Y.act g y₀) := by
      apply Fin.ext
      dsimp only [encode, k]
      rw [Nat.mul_add_div hn_pos, Nat.div_eq_of_lt (e y₀).isLt, Nat.add_zero]
    have henc2 : (encode k).2 = e y₀ := by
      apply Fin.ext
      dsimp only [encode, k]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (e y₀).isLt]
    have hnot := hRp_sep k (by rw [henc1, henc2]; exact hene)
    rw [henc1, henc2, e.symm_apply_apply, e.symm_apply_apply] at hnot
    exact hnot (hNstab g y₀ hg k)
  · rintro ⟨_, N, hN, hNsub⟩
    obtain ⟨n, q, hq_surj, hq_iff⟩ := G.openNormal_finIndex hN
    have htrans := ((part2a_connected_iff_transitive G Y).mp hconn).2
    obtain ⟨m, q', hq'_surj, hq'_iff⟩ := fin_quot_of_surj_fin q hq_surj
      (fun a b => Y.act a y₀ = Y.act b y₀)
      (fun _ => rfl)
      (fun h => h.symm)
      (fun h1 h2 => h1.trans h2)
      (fun a b hab => by
        have hNab := (hq_iff a b).mp hab
        have hstab := hNsub _ hNab
        dsimp only [Stab] at hstab
        have h1 := congrArg (Y.act a) hstab
        rw [← Y.act_mul, ← G.mul_assoc, mul_inv_cancel, G.one_mul] at h1
        exact h1.symm)
    let toFin : Y.carrier → Fin m := fun y => q' (Classical.choose (htrans y₀ y))
    let fromFin : Fin m → Y.carrier := fun i => Y.act (Classical.choose (hq'_surj i)) y₀
    refine ⟨m, ⟨⟨toFin, fromFin, ?_, ?_⟩⟩⟩
    · intro y
      dsimp only [toFin, fromFin]
      have h1 : q' (Classical.choose (hq'_surj (q' (Classical.choose (htrans y₀ y))))) =
          q' (Classical.choose (htrans y₀ y)) := Classical.choose_spec (hq'_surj _)
      have h2 := (hq'_iff _ _).mp h1
      exact h2.trans (Classical.choose_spec (htrans y₀ y))
    · intro i
      dsimp only [toFin, fromFin]
      have h1 : Y.act (Classical.choose (htrans y₀ (Y.act (Classical.choose (hq'_surj i)) y₀))) y₀ =
          Y.act (Classical.choose (hq'_surj i)) y₀ := Classical.choose_spec (htrans y₀ _)
      exact ((hq'_iff _ _).mpr h1).trans (Classical.choose_spec (hq'_surj i))

end Part2

/-!
## Section 5: Part 3 — Automorphism Groups, Galois Coverings & Quotient Profinite Group
-/

section Part3

lemma proFinGAut_ext {G : ProfiniteGrp} {Y : ProFinGSet G}
    {φ₁ φ₂ : ProFinGAut G Y} (h : φ₁.toFun.toFun = φ₂.toFun.toFun) : φ₁ = φ₂ := by
  have hto : φ₁.toFun = φ₂.toFun := proFinGMap_eq h
  have hinv_fun : φ₁.invFun.toFun = φ₂.invFun.toFun := by
    funext y
    have h1 := φ₁.right_inv y
    have h2 := φ₂.right_inv y
    have h3 : φ₂.toFun.toFun (φ₁.invFun.toFun y) = φ₂.toFun.toFun (φ₂.invFun.toFun y) := by
      rw [h2, ← h, h1]
    have h4 := congrArg φ₂.invFun.toFun h3
    rw [φ₂.left_inv, φ₂.left_inv] at h4
    exact h4
  have hinv : φ₁.invFun = φ₂.invFun := proFinGMap_eq hinv_fun
  cases φ₁; cases φ₂; simp only at hto hinv; subst hto; subst hinv; rfl

lemma normalizer_mul (G : ProfiniteGrp) (H : G.carrier → Prop) {g₁ g₂ : G.carrier}
    (h1 : Normalizer G H g₁) (h2 : Normalizer G H g₂) :
    Normalizer G H (G.mul g₁ g₂) := by
  intro h
  rw [h2 h, h1 (G.mul (G.mul g₂ h) (G.inv g₂))]
  have heq : G.mul (G.mul g₁ (G.mul (G.mul g₂ h) (G.inv g₂))) (G.inv g₁) =
      G.mul (G.mul (G.mul g₁ g₂) h) (G.inv (G.mul g₁ g₂)) := by
    rw [inv_mul, G.mul_assoc, G.mul_assoc, G.mul_assoc, G.mul_assoc, G.mul_assoc]
  rw [heq]

lemma normalizer_inv (G : ProfiniteGrp) (H : G.carrier → Prop) {g : G.carrier}
    (hg : Normalizer G H g) :
    Normalizer G H (G.inv g) := by
  intro h
  have h1 := hg (G.mul (G.mul (G.inv g) h) (G.inv (G.inv g)))
  have heq : G.mul (G.mul g (G.mul (G.mul (G.inv g) h) (G.inv (G.inv g)))) (G.inv g) = h := by
    rw [inv_inv, ← G.mul_assoc g, ← G.mul_assoc g, mul_inv_cancel, G.one_mul,
        G.mul_assoc, mul_inv_cancel, G.mul_one]
  rw [heq] at h1
  exact h1.symm

theorem part3a_aut_normalizer (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier)
    (hconn : IsConnected Y) :
    ∃ ψ : { g : G.carrier // Normalizer G (Stab G Y y₀) g } → ProFinGAut G Y,
      Function.Surjective ψ ∧
      (∀ g₁ g₂, ∃ h₁₂ : Normalizer G (Stab G Y y₀) (G.mul g₁.1 g₂.1),
        ψ ⟨G.mul g₁.1 g₂.1, h₁₂⟩ = autComp (ψ g₁) (ψ g₂)) ∧
      (∀ g₁ g₂, ψ g₁ = ψ g₂ ↔ Stab G Y y₀ (G.mul (G.inv g₁.1) g₂.1)) := by
  let H := Stab G Y y₀
  have hfix : ∀ (g : G.carrier), Normalizer G H g →
      ∀ h, H h → Y.act h (Y.act (G.inv g) y₀) = Y.act (G.inv g) y₀ := by
    intro g hg h hh
    have hconj : H (G.mul (G.mul g h) (G.inv g)) := (hg h).mp hh
    dsimp only [H, Stab] at hconj
    rw [← Y.act_mul]
    have heq : G.mul h (G.inv g) = G.mul (G.inv g) (G.mul (G.mul g h) (G.inv g)) := by
      rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
    rw [heq, Y.act_mul, hconj]
  let mkAut : { g : G.carrier // Normalizer G H g } → ProFinGAut G Y := fun g =>
    let fwd := mkProFinGMap_of_stab_le y₀ (Y.act (G.inv g.1) y₀) hconn (hfix g.1 g.2)
    let bwd := mkProFinGMap_of_stab_le y₀ (Y.act g.1 y₀) hconn (by
      have hinv := hfix (G.inv g.1) (normalizer_inv G H g.2)
      rw [inv_inv] at hinv; exact hinv)
    have hfwd0 : fwd.toFun y₀ = Y.act (G.inv g.1) y₀ :=
      mkProFinGMap_apply_base y₀ (Y.act (G.inv g.1) y₀) hconn (hfix g.1 g.2)
    have hbwd0 : bwd.toFun y₀ = Y.act g.1 y₀ :=
      mkProFinGMap_apply_base y₀ (Y.act g.1 y₀) hconn _
    let idY : ProFinGMap Y Y := ⟨id, fun _ _ => rfl, fun _ hR => hR⟩
    have hleft := proFinGMap_unique_on_connected y₀ hconn (proFinGMapComp bwd fwd) idY (by
      dsimp only [proFinGMapComp, idY, id]
      rw [hfwd0, bwd.map_act, hbwd0, ← Y.act_mul, G.inv_mul_cancel, Y.act_one])
    have hright := proFinGMap_unique_on_connected y₀ hconn (proFinGMapComp fwd bwd) idY (by
      dsimp only [proFinGMapComp, idY, id]
      rw [hbwd0, fwd.map_act, hfwd0, ← Y.act_mul, mul_inv_cancel, Y.act_one])
    ⟨fwd, bwd, fun y => congrFun hleft y, fun y => congrFun hright y⟩
  have hmkAut0 : ∀ g, (mkAut g).toFun.toFun y₀ = Y.act (G.inv g.1) y₀ := fun g =>
    mkProFinGMap_apply_base y₀ (Y.act (G.inv g.1) y₀) hconn (hfix g.1 g.2)
  refine ⟨mkAut, ?_, ?_, ?_⟩
  · intro φ
    have htrans := ((part2a_connected_iff_transitive G Y).mp hconn).2
    obtain ⟨a, ha⟩ := htrans y₀ (φ.toFun.toFun y₀)
    obtain ⟨b, hb⟩ := htrans y₀ (φ.invFun.toFun y₀)
    let g := G.inv a
    have hg_act : φ.toFun.toFun y₀ = Y.act (G.inv g) y₀ := by
      dsimp only [g]; rw [inv_inv]; exact ha.symm
    have hba : H (G.mul b a) := by
      dsimp only [H, Stab]
      rw [Y.act_mul, ha, ← φ.toFun.map_act, hb, φ.right_inv]
    have hnorm : Normalizer G H g := by
      intro h
      constructor
      · intro hh
        dsimp only [H, Stab] at hh ⊢
        have h1 : φ.toFun.toFun (Y.act h y₀) = φ.toFun.toFun y₀ := by rw [hh]
        rw [φ.toFun.map_act, hg_act] at h1
        have h2 := congrArg (Y.act g) h1
        rw [← Y.act_mul, ← Y.act_mul, ← Y.act_mul, mul_inv_cancel, Y.act_one] at h2
        exact h2
      · intro hh
        dsimp only [H, Stab] at hh ⊢
        have h1 : Y.act h (φ.toFun.toFun y₀) = φ.toFun.toFun y₀ := by
          rw [hg_act, ← Y.act_mul]
          have heq : G.mul h (G.inv g) = G.mul (G.inv g) (G.mul (G.mul g h) (G.inv g)) := by
            rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
          rw [heq, Y.act_mul, hh]
        rw [← φ.toFun.map_act] at h1
        have h2 := congrArg φ.invFun.toFun h1
        rw [φ.left_inv, φ.left_inv] at h2
        exact h2
    refine ⟨⟨g, hnorm⟩, ?_⟩
    apply proFinGAut_ext
    apply proFinGMap_unique_on_connected y₀ hconn
    rw [hmkAut0 ⟨g, hnorm⟩, hg_act]
  · intro g₁ g₂
    have h12 : Normalizer G H (G.mul g₁.1 g₂.1) := normalizer_mul G H g₁.2 g₂.2
    refine ⟨h12, ?_⟩
    apply proFinGAut_ext
    apply proFinGMap_unique_on_connected y₀ hconn
    dsimp only [autComp, proFinGMapComp]
    rw [hmkAut0 ⟨G.mul g₁.1 g₂.1, h12⟩, hmkAut0 g₂, (mkAut g₁).toFun.map_act,
        hmkAut0 g₁, ← Y.act_mul, inv_mul]
  · intro g₁ g₂
    constructor
    · intro heq
      have h0 : (mkAut g₁).toFun.toFun y₀ = (mkAut g₂).toFun.toFun y₀ :=
        congrArg (fun φ => φ.toFun.toFun y₀) heq
      rw [hmkAut0 g₁, hmkAut0 g₂] at h0
      have h1 := congrArg (Y.act g₂.1) h0
      rw [← Y.act_mul, ← Y.act_mul, mul_inv_cancel, Y.act_one] at h1
      have hmem : H (G.mul g₂.1 (G.inv g₁.1)) := h1
      have hconj := (normalizer_inv G H g₁.2 _).mp hmem
      rw [inv_inv, G.mul_assoc, G.mul_assoc, G.inv_mul_cancel, G.mul_one] at hconj
      exact hconj
    · intro hmem
      apply proFinGAut_ext
      apply proFinGMap_unique_on_connected y₀ hconn
      rw [hmkAut0 g₁, hmkAut0 g₂]
      have hconj : H (G.mul g₂.1 (G.inv g₁.1)) := by
        have h1 := (g₁.2 (G.mul (G.inv g₁.1) g₂.1)).mp hmem
        rw [← G.mul_assoc g₁.1, mul_inv_cancel, G.one_mul] at h1
        exact h1
      dsimp only [H, Stab] at hconj
      have h2 := congrArg (Y.act (G.inv g₂.1)) hconj
      rw [← Y.act_mul, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at h2
      exact h2

theorem part3b_galois_iff_closedNormal (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier)
    (hconn : IsConnected Y) :
    IsGaloisCovering G Y ↔ IsClosedNormalSubgroup G (Stab G Y y₀) := by
  obtain ⟨ψ, hψ_surj, _, _⟩ := part3a_aut_normalizer G Y y₀ hconn
  constructor
  · intro ⟨_, hgal⟩
    refine ⟨part2c_stab_closed G Y y₀, fun g a ha => ?_⟩
    obtain ⟨φ, hφ⟩ := hgal y₀ (Y.act (G.inv g) y₀)
    obtain ⟨⟨g₁, hg₁⟩, rfl⟩ := hψ_surj φ
    have htrans := ((part2a_connected_iff_transitive G Y).mp hconn).2
    have hfix : ∀ h, Stab G Y y₀ h → Y.act h (Y.act (G.inv g) y₀) = Y.act (G.inv g) y₀ := by
      intro h hh
      dsimp only [Stab] at hh
      rw [← hφ, ← (ψ ⟨g₁, hg₁⟩).toFun.map_act, hh]
    have h1 := hfix a ha
    have h2 := congrArg (Y.act g) h1
    rw [← Y.act_mul, ← Y.act_mul, ← Y.act_mul, mul_inv_cancel, Y.act_one] at h2
    exact h2
  · intro ⟨_, hnorm⟩
    refine ⟨hconn, fun y₁ y₂ => ?_⟩
    have htrans := ((part2a_connected_iff_transitive G Y).mp hconn).2
    obtain ⟨a, rfl⟩ := htrans y₀ y₁
    obtain ⟨b, rfl⟩ := htrans y₀ y₂
    have hNall : ∀ x, Normalizer G (Stab G Y y₀) x := fun x h =>
      ⟨fun hh => hnorm x h hh, fun hh => by
        have h1 := hnorm (G.inv x) _ hh
        rw [inv_inv, ← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul,
            G.mul_assoc, G.inv_mul_cancel, G.mul_one] at h1
        exact h1⟩
    let g := G.mul (G.inv b) a
    have hfix : ∀ h, Stab G Y y₀ h → Y.act h (Y.act (G.inv g) y₀) = Y.act (G.inv g) y₀ := by
      intro h hh
      have hconj := hnorm g h hh
      dsimp only [Stab] at hconj
      rw [← Y.act_mul]
      have heq : G.mul h (G.inv g) = G.mul (G.inv g) (G.mul (G.mul g h) (G.inv g)) := by
        rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
      rw [heq, Y.act_mul, hconj]
    let fwd := mkProFinGMap_of_stab_le y₀ (Y.act (G.inv g) y₀) hconn hfix
    let bwd := mkProFinGMap_of_stab_le y₀ (Y.act g y₀) hconn (by
      intro h hh
      have hconj := hnorm (G.inv g) h hh
      dsimp only [Stab] at hconj
      rw [inv_inv] at hconj
      rw [← Y.act_mul]
      have heq : G.mul h g = G.mul g (G.mul (G.mul (G.inv g) h) g) := by
        rw [← G.mul_assoc g, ← G.mul_assoc g, mul_inv_cancel, G.one_mul]
      rw [heq, Y.act_mul, hconj])
    have hfwd0 : fwd.toFun y₀ = Y.act (G.inv g) y₀ :=
      mkProFinGMap_apply_base y₀ (Y.act (G.inv g) y₀) hconn hfix
    have hbwd0 : bwd.toFun y₀ = Y.act g y₀ :=
      mkProFinGMap_apply_base y₀ (Y.act g y₀) hconn _
    let idY : ProFinGMap Y Y := ⟨id, fun _ _ => rfl, fun _ hR => hR⟩
    have hleft := proFinGMap_unique_on_connected y₀ hconn (proFinGMapComp bwd fwd) idY (by
      dsimp only [proFinGMapComp, idY, id]
      rw [hfwd0, bwd.map_act, hbwd0, ← Y.act_mul, G.inv_mul_cancel, Y.act_one])
    have hright := proFinGMap_unique_on_connected y₀ hconn (proFinGMapComp fwd bwd) idY (by
      dsimp only [proFinGMapComp, idY, id]
      rw [hbwd0, fwd.map_act, hfwd0, ← Y.act_mul, mul_inv_cancel, Y.act_one])
    refine ⟨⟨fwd, bwd, fun y => congrFun hleft y, fun y => congrFun hright y⟩, ?_⟩
    rw [fwd.map_act, hfwd0, ← Y.act_mul]
    dsimp only [g]
    rw [inv_mul, inv_inv, ← G.mul_assoc, mul_inv_cancel, G.one_mul]

/-- Quotient profinite group Q = G/H for a closed normal subgroup H. -/
def quotMul (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedNormalSubgroup G H) :
    CosetSpace G H → CosetSpace G H → CosetSpace G H :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk (CosetRel G H) (G.mul a b))
      (fun b₁ b₂ hb => Quot.sound (by
        dsimp only [CosetRel] at hb ⊢
        rw [inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv a), G.inv_mul_cancel, G.one_mul]
        exact hb)))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y fun b => Quot.sound (by
      dsimp only [CosetRel] at ha ⊢
      have hconj := hH.2 (G.inv b) _ ha
      rw [inv_inv, G.mul_assoc] at hconj
      have heq : G.mul (G.inv (G.mul a₁ b)) (G.mul a₂ b) =
          G.mul (G.inv b) (G.mul (G.mul (G.inv a₁) a₂) b) := by
        rw [inv_mul, G.mul_assoc, G.mul_assoc]
      rw [heq]
      exact hconj))

def quotInv (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedNormalSubgroup G H) :
    CosetSpace G H → CosetSpace G H :=
  Quot.lift (fun a => Quot.mk (CosetRel G H) (G.inv a)) (fun a₁ a₂ ha => Quot.sound (by
    dsimp only [CosetRel] at ha ⊢
    rw [inv_inv]
    have hconj := hH.2 a₁ _ (subgroup_inv_mul_symm G hH.1.1 ha)
    have heq : G.mul (G.mul a₁ (G.mul (G.inv a₂) a₁)) (G.inv a₁) = G.mul a₁ (G.inv a₂) := by
      rw [G.mul_assoc, G.mul_assoc, mul_inv_cancel, G.mul_one]
    rw [heq] at hconj
    exact hconj))

def quotOpenNormalN (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedNormalSubgroup G H)
    (N : G.carrier → Prop) : CosetSpace G H → Prop :=
  Quot.lift (fun a => ∃ h, H h ∧ N (G.mul a h)) (fun a₁ a₂ ha => propext (by
    constructor
    · rintro ⟨h, hh, hNa1⟩
      refine ⟨G.mul (G.mul (G.inv a₂) a₁) h,
        hH.1.1.2.1 _ _ (subgroup_inv_mul_symm G hH.1.1 ha) hh, ?_⟩
      rw [← G.mul_assoc, ← G.mul_assoc, mul_inv_cancel, G.one_mul]
      exact hNa1
    · rintro ⟨h, hh, hNa2⟩
      refine ⟨G.mul (G.mul (G.inv a₁) a₂) h, hH.1.1.2.1 _ _ ha hh, ?_⟩
      rw [← G.mul_assoc, ← G.mul_assoc, mul_inv_cancel, G.one_mul]
      exact hNa2))

lemma quotOpenNormalN_isOpen (G : ProfiniteGrp) (H : G.carrier → Prop)
    (hH : IsClosedNormalSubgroup G H) (N : G.carrier → Prop) (hN : G.IsOpenNormal N) :
    quotOpenNormalN G H hH N (Quot.mk (CosetRel G H) G.one) ∧
    (∀ {a b}, quotOpenNormalN G H hH N a → quotOpenNormalN G H hH N b →
      quotOpenNormalN G H hH N (quotMul G H hH a b)) ∧
    (∀ {a}, quotOpenNormalN G H hH N a →
      quotOpenNormalN G H hH N (quotInv G H hH a)) ∧
    (∀ g {a}, quotOpenNormalN G H hH N a →
      quotOpenNormalN G H hH N (quotMul G H hH (quotMul G H hH g a) (quotInv G H hH g))) ∧
    ∃ M, G.IsOpenNormal M ∧ ∀ x, M x → quotOpenNormalN G H hH N (Quot.mk (CosetRel G H) x) := by
  refine ⟨⟨G.one, hH.1.1.1, by rw [G.one_mul]; exact G.openNormal_one hN⟩,
    ?_, ?_, ?_,
    ⟨N, hN, fun x hx => ⟨G.one, hH.1.1.1, by rw [G.mul_one]; exact hx⟩⟩⟩
  · intro u v hu hv
    induction u using Quot.ind with | _ a =>
    induction v using Quot.ind with | _ b =>
    obtain ⟨h1, hh1, hN1⟩ := hu
    obtain ⟨h2, hh2, hN2⟩ := hv
    refine ⟨G.mul (G.mul (G.inv b) (G.mul h1 b)) h2,
      hH.1.1.2.1 _ _ (by
        have hc := hH.2 (G.inv b) h1 hh1
        rw [inv_inv, G.mul_assoc] at hc
        exact hc) hh2, ?_⟩
    have hmul := G.openNormal_mul hN hN1 hN2
    have heq : G.mul (G.mul a b) (G.mul (G.mul (G.inv b) (G.mul h1 b)) h2) =
        G.mul (G.mul a h1) (G.mul b h2) := by
      rw [← G.mul_assoc (G.mul a b), ← G.mul_assoc (G.mul a b),
          G.mul_assoc a b (G.inv b), mul_inv_cancel, G.mul_one,
          ← G.mul_assoc a, G.mul_assoc (G.mul a h1)]
    rw [heq]
    exact hmul
  · intro u hu
    induction u using Quot.ind with | _ a =>
    obtain ⟨h, hh, hNa⟩ := hu
    refine ⟨G.inv h, hH.1.1.2.2 h hh, ?_⟩
    have hinv := G.openNormal_inv hN hNa
    rw [inv_mul] at hinv
    exact openNormal_mul_comm_mem G hN hinv
  · intro g u hu
    induction g using Quot.ind with | _ x =>
    induction u using Quot.ind with | _ a =>
    obtain ⟨h, hh, hNa⟩ := hu
    refine ⟨G.mul (G.mul x h) (G.inv x), hH.2 x h hh, ?_⟩
    have hc := G.openNormal_conj hN x hNa
    have heq : G.mul (G.mul (G.mul x a) (G.inv x)) (G.mul (G.mul x h) (G.inv x)) =
        G.mul (G.mul x (G.mul a h)) (G.inv x) := by
      rw [← G.mul_assoc (G.mul (G.mul x a) (G.inv x)),
          G.mul_assoc (G.mul x a) (G.inv x) (G.mul x h),
          ← G.mul_assoc (G.inv x), G.inv_mul_cancel, G.one_mul, G.mul_assoc x]
    rw [heq]
    exact hc

def quotProfiniteGrp (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedNormalSubgroup G H) :
    ProfiniteGrp where
  carrier := CosetSpace G H
  one := Quot.mk (CosetRel G H) G.one
  mul := quotMul G H hH
  inv := quotInv G H hH
  mul_assoc := fun u v w => Quot.inductionOn u fun a => Quot.inductionOn v fun b =>
    Quot.inductionOn w fun c => by dsimp only [quotMul]; rw [G.mul_assoc]
  one_mul := fun u => Quot.inductionOn u fun a => by dsimp only [quotMul]; rw [G.one_mul]
  mul_one := fun u => Quot.inductionOn u fun a => by dsimp only [quotMul]; rw [G.mul_one]
  inv_mul_cancel := fun u => Quot.inductionOn u fun a => by
    dsimp only [quotMul, quotInv]; rw [G.inv_mul_cancel]
  IsOpenNormal := fun M =>
    M (Quot.mk (CosetRel G H) G.one) ∧
    (∀ {a b}, M a → M b → M (quotMul G H hH a b)) ∧
    (∀ {a}, M a → M (quotInv G H hH a)) ∧
    (∀ g {a}, M a → M (quotMul G H hH (quotMul G H hH g a) (quotInv G H hH g))) ∧
    ∃ N, G.IsOpenNormal N ∧ ∀ x, N x → M (Quot.mk (CosetRel G H) x)
  openNormal_one := fun hM => hM.1
  openNormal_mul := fun hM => hM.2.1
  openNormal_inv := fun hM => hM.2.2.1
  openNormal_conj := fun hM => hM.2.2.2.1
  openNormal_finIndex := fun {M} hM => by
    obtain ⟨h1, hmul, hinv, _, N, hN, hNsub⟩ := hM
    obtain ⟨n, q, hq_surj, hq_iff⟩ := G.openNormal_finIndex hN
    obtain ⟨m, q', hq'_surj, hq'_iff⟩ := fin_quot_of_surj_fin q hq_surj
      (fun a b => M (Quot.mk (CosetRel G H) (G.mul (G.inv a) b)))
      (fun a => by rw [G.inv_mul_cancel]; exact h1)
      (fun {a b} hab => by
        have h2 := hinv hab
        dsimp only [quotInv] at h2
        rw [inv_mul, inv_inv] at h2
        exact h2)
      (fun {a b c} hab hbc => by
        have h2 := hmul hab hbc
        dsimp only [quotMul] at h2
        rw [G.mul_assoc, ← G.mul_assoc b, mul_inv_cancel, G.one_mul] at h2
        exact h2)
      (fun a b hab => hNsub _ ((hq_iff a b).mp hab))
    let f : CosetSpace G H → Fin m :=
      Quot.lift q' (fun a b hab => (hq'_iff a b).mpr (by
        have heq : (Quot.mk (CosetRel G H) (G.mul (G.inv a) b) : CosetSpace G H) =
            Quot.mk (CosetRel G H) G.one := by
          apply (coset_eq_iff G H hH.1.1 _ _).mpr
          rw [G.mul_one]
          exact hH.1.1.2.2 _ hab
        rw [heq]; exact h1))
    refine ⟨m, f, fun y => ?_, fun u v => ?_⟩
    · obtain ⟨a, rfl⟩ := hq'_surj y
      exact ⟨Quot.mk (CosetRel G H) a, rfl⟩
    · exact Quot.inductionOn u fun a => Quot.inductionOn v fun b => hq'_iff a b
  openNormal_univ := ⟨trivial, fun {_ _} _ _ => trivial, fun {_} _ => trivial,
    fun _ {_} _ => trivial, ⟨fun _ => True, G.openNormal_univ, fun _ _ => trivial⟩⟩
  openNormal_inter := fun h₁ h₂ => by
    obtain ⟨o1, m1, i1, c1, N₁, hN₁, sub1⟩ := h₁
    obtain ⟨o2, m2, i2, c2, N₂, hN₂, sub2⟩ := h₂
    exact ⟨⟨o1, o2⟩, fun {_ _} ha hb => ⟨m1 ha.1 hb.1, m2 ha.2 hb.2⟩,
      fun {_} ha => ⟨i1 ha.1, i2 ha.2⟩, fun g {_} ha => ⟨c1 g ha.1, c2 g ha.2⟩,
      ⟨fun x => N₁ x ∧ N₂ x, G.openNormal_inter hN₁ hN₂,
        fun x hx => ⟨sub1 x hx.1, sub2 x hx.2⟩⟩⟩
  openNormal_superset := fun hN hsub h1 hmul hinv hconj => by
    obtain ⟨_, _, _, _, K, hK, hKsub⟩ := hN
    exact ⟨h1, hmul, hinv, hconj, ⟨K, hK, fun x hx => hsub _ (hKsub x hx)⟩⟩
  separated := fun u hu => by
    induction u using Quot.ind with | _ a =>
    apply (coset_eq_iff G H hH.1.1 a G.one).mpr
    rw [G.mul_one]
    exact hH.1.2 (G.inv a) (fun N hN => by
      have hmem := hu (quotOpenNormalN G H hH N) (quotOpenNormalN_isOpen G H hH N hN)
      obtain ⟨h, hh, hNah⟩ := hmem
      refine ⟨h, hh, ?_⟩
      rw [inv_inv]
      exact hNah)
  complete := fun f hcompat => by
    let Idx := { N : G.carrier → Prop // G.IsOpenNormal N }
    let S : FinProjSys :=
      { Idx := Idx
        le := fun i j => ∀ x, j.1 x → i.1 x
        le_refl := fun _ _ h => h
        le_trans := fun hij hjk x hx => hij x (hjk x hx)
        directed := fun i j =>
          ⟨⟨fun x => i.1 x ∧ j.1 x, G.openNormal_inter i.2 j.2⟩,
           fun _ h => h.1, fun _ h => h.2⟩
        size := fun i => openNormalSize G i.1 i.2
        proj := fun {i j} _ x => openNormalProj G i.2 j.2 x
        proj_refl := fun i x => openNormalProj_refl G i.2 x
        proj_comp := fun {i j k} hij hjk x =>
          openNormalProj_comp G i.2 j.2 k.2 hij hjk x }
    let A : (i : S.Idx) → Fin (S.size i) → Prop := fun i x =>
      ∃ g, openNormalQuot G i.1 i.2 g = x ∧
        quotOpenNormalN G H hH i.1
          (quotMul G H hH (quotInv G H hH (Quot.mk (CosetRel G H) g))
            (f (quotOpenNormalN G H hH i.1) (quotOpenNormalN_isOpen G H hH i.1 i.2)))
    have hA_ne : ∀ i : S.Idx, ∃ x, A i x := by
      intro i
      generalize hz : f (quotOpenNormalN G H hH i.1) (quotOpenNormalN_isOpen G H hH i.1 i.2) = z
      induction z using Quot.ind with | _ a =>
      exact ⟨openNormalQuot G i.1 i.2 a, a, rfl, by
        rw [hz]; exact ⟨G.one, hH.1.1.1, by rw [G.inv_mul_cancel, G.one_mul]; exact G.openNormal_one i.2⟩⟩
    have hA_map : ∀ {i j : S.Idx} (h : S.le i j) x, A j x → A i (S.proj h x) := by
      intro i j h x ⟨g, hgx, hgRel⟩
      refine ⟨g, ?_, ?_⟩
      · rw [← hgx]; exact (openNormalProj_eq G i.2 j.2 h g).symm
      · have hsub : ∀ u, quotOpenNormalN G H hH j.1 u →
            quotOpenNormalN G H hH i.1 u := by
          intro u hu
          induction u using Quot.ind with | _ a =>
          obtain ⟨hh_el, hh, hNj⟩ := hu
          exact ⟨hh_el, hh, h _ hNj⟩
        have h1 : quotOpenNormalN G H hH i.1
            (quotMul G H hH (quotInv G H hH (Quot.mk (CosetRel G H) g))
              (f (quotOpenNormalN G H hH j.1) (quotOpenNormalN_isOpen G H hH j.1 j.2))) :=
          hsub _ hgRel
        have h2 := hcompat (quotOpenNormalN G H hH j.1) (quotOpenNormalN_isOpen G H hH j.1 j.2)
          (quotOpenNormalN G H hH i.1) (quotOpenNormalN_isOpen G H hH i.1 i.2) hsub
        have hprod := (quotOpenNormalN_isOpen G H hH i.1 i.2).2.1 h1 h2
        have hassoc : ∀ u v w : CosetSpace G H,
            quotMul G H hH (quotMul G H hH (quotInv G H hH u) v)
              (quotMul G H hH (quotInv G H hH v) w) =
            quotMul G H hH (quotInv G H hH u) w := fun u v w =>
          Quot.inductionOn u fun a => Quot.inductionOn v fun b => Quot.inductionOn w fun c => by
            dsimp only [quotMul, quotInv]
            rw [G.mul_assoc, ← G.mul_assoc b, mul_inv_cancel, G.one_mul]
        rw [hassoc (Quot.mk (CosetRel G H) g)
          (f (quotOpenNormalN G H hH j.1) (quotOpenNormalN_isOpen G H hH j.1 j.2))
          (f (quotOpenNormalN G H hH i.1) (quotOpenNormalN_isOpen G H hH i.1 i.2))] at hprod
        exact hprod
    obtain ⟨c, hcA, hcCompat⟩ := invLim_nonempty S A hA_ne hA_map
    let fg : (N : G.carrier → Prop) → G.IsOpenNormal N → G.carrier := fun N hN =>
      Classical.choose (openNormalQuot_surj G N hN (c ⟨N, hN⟩))
    have hfg_q : ∀ N hN, openNormalQuot G N hN (fg N hN) = c ⟨N, hN⟩ := fun N hN =>
      Classical.choose_spec (openNormalQuot_surj G N hN (c ⟨N, hN⟩))
    have hfg_compat : ∀ N₁ (h₁ : G.IsOpenNormal N₁) N₂ (h₂ : G.IsOpenNormal N₂),
        (∀ x, N₁ x → N₂ x) → N₂ (G.mul (G.inv (fg N₁ h₁)) (fg N₂ h₂)) := by
      intro N₁ h₁ N₂ h₂ hsub
      apply (openNormalQuot_iff G N₂ h₂ _ _).mp
      have hproj := hcCompat (i := ⟨N₂, h₂⟩) (j := ⟨N₁, h₁⟩) hsub
      dsimp only [S] at hproj
      rw [← hfg_q N₁ h₁] at hproj
      rw [openNormalProj_eq G h₂ h₁ hsub (fg N₁ h₁)] at hproj
      rw [hfg_q N₂ h₂]
      exact hproj
    obtain ⟨g, hg⟩ := G.complete fg hfg_compat
    refine ⟨Quot.mk (CosetRel G H) g, fun M hM => ?_⟩
    have ⟨_, hMmul, _, _, N, hN, hNsub⟩ := hM
    have hQN_sub_M : ∀ u, quotOpenNormalN G H hH N u → M u := fun u =>
      Quot.inductionOn u fun a ⟨h, hh, hNah⟩ => by
        have heq : (Quot.mk (CosetRel G H) (G.mul a h) : CosetSpace G H) =
            Quot.mk (CosetRel G H) a := by
          apply (coset_eq_iff G H hH.1.1 _ _).mpr
          rw [inv_mul, G.mul_assoc, G.inv_mul_cancel, G.mul_one]
          exact hH.1.1.2.2 h hh
        rw [← heq]
        exact hNsub _ hNah
    obtain ⟨g', hg'q, hg'Rel⟩ := hcA ⟨N, hN⟩
    have hNgg' : N (G.mul (G.inv g) g') := by
      apply (openNormalQuot_iff G N hN g g').mp
      rw [hg'q, ← hfg_q N hN]
      exact (openNormalQuot_iff G N hN g (fg N hN)).mpr (hg N hN)
    have h1 : M (quotMul G H hH (quotInv G H hH (Quot.mk (CosetRel G H) g))
        (Quot.mk (CosetRel G H) g')) := hNsub _ hNgg'
    have h2 : M (quotMul G H hH (quotInv G H hH (Quot.mk (CosetRel G H) g'))
        (f (quotOpenNormalN G H hH N) (quotOpenNormalN_isOpen G H hH N hN))) :=
      hQN_sub_M _ hg'Rel
    have h3 : M (quotMul G H hH
        (quotInv G H hH (f (quotOpenNormalN G H hH N) (quotOpenNormalN_isOpen G H hH N hN)))
        (f M hM)) :=
      hcompat (quotOpenNormalN G H hH N) (quotOpenNormalN_isOpen G H hH N hN) M hM hQN_sub_M
    have h12 := hMmul h1 h2
    have h123 := hMmul h12 h3
    have hassoc : ∀ u v w : CosetSpace G H,
        quotMul G H hH (quotMul G H hH (quotInv G H hH u) v)
          (quotMul G H hH (quotInv G H hH v) w) =
        quotMul G H hH (quotInv G H hH u) w := fun u v w =>
      Quot.inductionOn u fun a => Quot.inductionOn v fun b => Quot.inductionOn w fun c => by
        dsimp only [quotMul, quotInv]
        rw [G.mul_assoc, ← G.mul_assoc b, mul_inv_cancel, G.one_mul]
    rw [hassoc (Quot.mk (CosetRel G H) g) (Quot.mk (CosetRel G H) g')
          (f (quotOpenNormalN G H hH N) (quotOpenNormalN_isOpen G H hH N hN)),
        hassoc (Quot.mk (CosetRel G H) g)
          (f (quotOpenNormalN G H hH N) (quotOpenNormalN_isOpen G H hH N hN)) (f M hM)] at h123
    exact h123

theorem part3c_galois_quot (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier)
    (hgal : IsGaloisCovering G Y) :
    ∃ (Q : ProfiniteGrp) (q : ProfiniteGrpHom G Q) (e : Q.carrier ≃ ProFinGAut G Y),
      Function.Surjective q.toFun ∧
      (∀ g, q.toFun g = Q.one ↔ Stab G Y y₀ g) ∧
      (∀ a b, e (Q.mul a b) = autComp (e a) (e b)) := by
  have hH : IsClosedNormalSubgroup G (Stab G Y y₀) :=
    (part3b_galois_iff_closedNormal G Y y₀ hgal.1).mp hgal
  let Q := quotProfiniteGrp G (Stab G Y y₀) hH
  let q : ProfiniteGrpHom G Q :=
    { toFun := Quot.mk (CosetRel G (Stab G Y y₀))
      map_mul := fun _ _ => rfl
      continuous := fun M hM => by
        obtain ⟨h1, hmul, hinv, hconj, N, hN, hNsub⟩ := hM
        exact G.openNormal_superset hN hNsub h1
          (fun {_ _} ha hb => hmul ha hb) (fun {_} ha => hinv ha)
          (fun g {_} ha => hconj (Quot.mk (CosetRel G (Stab G Y y₀)) g) ha) }
  obtain ⟨ψ, hψ_surj, hψ_mul, hψ_ker⟩ := part3a_aut_normalizer G Y y₀ hgal.1
  have hNall : ∀ g, Normalizer G (Stab G Y y₀) g := fun g h =>
    ⟨fun hh => hH.2 g h hh, fun hh => by
      have h1 := hH.2 (G.inv g) _ hh
      rw [inv_inv, ← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul,
          G.mul_assoc, G.inv_mul_cancel, G.mul_one] at h1
      exact h1⟩
  let toAut : Q.carrier → ProFinGAut G Y :=
    Quot.lift (fun g => ψ ⟨g, hNall g⟩) (fun a b hab => (hψ_ker ⟨a, hNall a⟩ ⟨b, hNall b⟩).mpr hab)
  have htoAut_surj : Function.Surjective toAut := fun φ => by
    obtain ⟨⟨g, _⟩, rfl⟩ := hψ_surj φ
    exact ⟨Quot.mk (CosetRel G (Stab G Y y₀)) g, rfl⟩
  have htoAut_inj : Function.Injective toAut := by
    intro u v huv
    induction u using Quot.ind with | _ a =>
    induction v using Quot.ind with | _ b =>
    apply (coset_eq_iff G (Stab G Y y₀) hH.1.1 a b).mpr
    exact (hψ_ker ⟨a, hNall a⟩ ⟨b, hNall b⟩).mp huv
  let fromAut : ProFinGAut G Y → Q.carrier := fun φ => Classical.choose (htoAut_surj φ)
  let e : Q.carrier ≃ ProFinGAut G Y :=
    { toFun := toAut
      invFun := fromAut
      left_inv := fun u => htoAut_inj (Classical.choose_spec (htoAut_surj (toAut u)))
      right_inv := fun φ => Classical.choose_spec (htoAut_surj φ) }
  refine ⟨Q, q, e, fun u => Quot.inductionOn u fun g => ⟨g, rfl⟩, ?_, ?_⟩
  · intro g
    change (Quot.mk (CosetRel G (Stab G Y y₀)) g : CosetSpace G (Stab G Y y₀)) =
      Quot.mk (CosetRel G (Stab G Y y₀)) G.one ↔ Stab G Y y₀ g
    rw [coset_eq_iff G (Stab G Y y₀) hH.1.1 g G.one, G.mul_one]
    exact ⟨fun h => by have := hH.1.1.2.2 _ h; rw [inv_inv] at this; exact this,
           fun h => hH.1.1.2.2 _ h⟩
  · intro u v
    refine Quot.inductionOn u fun a => Quot.inductionOn v fun b => ?_
    obtain ⟨h12, hmul⟩ := hψ_mul ⟨a, hNall a⟩ ⟨b, hNall b⟩
    exact hmul

theorem part3d_universal (G : ProfiniteGrp) :
    ∃ (Y_univ : ProFinGSet G) (y₀ : Y_univ.carrier)
      (e : G.carrier ≃ ProFinGAut G Y_univ),
      IsGaloisCovering G Y_univ ∧
      Stab G Y_univ y₀ = (fun g => g = G.one) ∧
      (∀ a b, e (G.mul a b) = autComp (e a) (e b)) := by
  have htriv := trivial_isClosedNormal G
  obtain ⟨Y_univ, y₀, hconn, hstab⟩ := part2b_coset_realizes_closed G (fun g => g = G.one) htriv.1
  have hgal : IsGaloisCovering G Y_univ :=
    (part3b_galois_iff_closedNormal G Y_univ y₀ hconn).mpr (by rw [hstab]; exact htriv)
  obtain ⟨ψ, hψ_surj, hψ_mul, hψ_ker⟩ := part3a_aut_normalizer G Y_univ y₀ hconn
  have hNall : ∀ g, Normalizer G (Stab G Y_univ y₀) g := fun g h => by
    rw [hstab]
    constructor
    · intro hh; rw [hh, G.mul_one, mul_inv_cancel]
    · intro hh
      have h1 := congrArg (fun x => G.mul (G.inv g) (G.mul x g)) hh
      rw [G.one_mul, G.mul_assoc, G.inv_mul_cancel, G.mul_one,
          ← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at h1
      have h2 := congrArg (G.mul (G.inv g)) hh
      rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.mul_one] at h2
      have h3 := congrArg (fun x => G.mul x g) h2
      rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one] at h3
      exact h3
  let toAut : G.carrier → ProFinGAut G Y_univ := fun g => ψ ⟨g, hNall g⟩
  have hsurj : Function.Surjective toAut := fun φ => by
    obtain ⟨⟨g, _⟩, rfl⟩ := hψ_surj φ
    exact ⟨g, rfl⟩
  have hinj : Function.Injective toAut := fun a b hab => by
    have h1 : Stab G Y_univ y₀ (G.mul (G.inv a) b) := (hψ_ker ⟨a, hNall a⟩ ⟨b, hNall b⟩).mp hab
    rw [hstab] at h1
    exact eq_of_inv_mul_eq_one G h1
  let e : G.carrier ≃ ProFinGAut G Y_univ :=
    { toFun := toAut
      invFun := fun φ => Classical.choose (hsurj φ)
      left_inv := fun g => hinj (Classical.choose_spec (hsurj (toAut g)))
      right_inv := fun φ => Classical.choose_spec (hsurj φ) }
  refine ⟨Y_univ, y₀, e, hgal, hstab, fun a b => ?_⟩
  obtain ⟨_, hmul⟩ := hψ_mul ⟨a, hNall a⟩ ⟨b, hNall b⟩
  exact hmul

end Part3

/-!
## Section 6: Part 4 — Milne's X_{k^sep} -> X as an Infinite Galois Covering
-/

section Part4

theorem part4_milne_sep (G Gk : ProfiniteGrp) (p : ProfiniteGrpHom G Gk)
    (hp_surj : Function.Surjective p.toFun) :
    IsClosedNormalSubgroup G (fun g => p.toFun g = Gk.one) ∧
    ∃ (Y_sep : ProFinGSet G) (e_carrier : Y_sep.carrier ≃ Gk.carrier)
      (e_aut : Gk.carrier ≃ ProFinGAut G Y_sep),
      (∀ g y, e_carrier (Y_sep.act g y) = Gk.mul (p.toFun g) (e_carrier y)) ∧
      IsGaloisCovering G Y_sep ∧
      Stab G Y_sep (e_carrier.symm Gk.one) = (fun g => p.toFun g = Gk.one) ∧
      (∀ a b, e_aut (Gk.mul a b) = autComp (e_aut a) (e_aut b)) := by
  have hker : IsClosedNormalSubgroup G (fun g => p.toFun g = Gk.one) := by
    refine ⟨⟨⟨hom_map_one p, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro a b ha hb; rw [p.map_mul, ha, hb, Gk.one_mul]
    · intro a ha; rw [hom_map_inv, ha, inv_one]
    · intro g hg
      apply Gk.separated
      intro M hM
      obtain ⟨h, hh, hMh⟩ := hg (fun x => M (p.toFun x)) (p.continuous M hM)
      rw [p.map_mul, hom_map_inv, hh, Gk.mul_one] at hMh
      have hinv := Gk.openNormal_inv hM hMh
      rw [inv_inv] at hinv
      exact hinv
    · intro g a ha
      rw [p.map_mul, p.map_mul, ha, Gk.mul_one, hom_map_inv, mul_inv_cancel]
  let Y_sep : ProFinGSet G :=
    { carrier := Gk.carrier
      act := fun g y => Gk.mul (p.toFun g) y
      act_one := fun y => by rw [hom_map_one, Gk.one_mul]
      act_mul := fun g₁ g₂ y => by rw [p.map_mul, Gk.mul_assoc]
      IsOpenRel := fun R =>
        (∀ y, R y y) ∧
        (∀ {y₁ y₂}, R y₁ y₂ → R y₂ y₁) ∧
        (∀ {y₁ y₂ y₃}, R y₁ y₂ → R y₂ y₃ → R y₁ y₃) ∧
        (∀ k {y₁ y₂}, R y₁ y₂ → R (Gk.mul k y₁) (Gk.mul k y₂)) ∧
        ∃ M, Gk.IsOpenNormal M ∧ ∀ a b, M (Gk.mul (Gk.inv a) b) → R a b
      openRel_refl := fun hR => hR.1
      openRel_symm := fun hR => hR.2.1
      openRel_trans := fun hR => hR.2.2.1
      openRel_equivariant := fun {_} hR g {_ _} h => hR.2.2.2.1 (p.toFun g) h
      openRel_finQuot := fun {R} hR => by
        obtain ⟨hrefl, hsymm, htrans, _, M, hM, hMsub⟩ := hR
        obtain ⟨n, q, hq_surj, hq_iff⟩ := Gk.openNormal_finIndex hM
        exact fin_quot_of_surj_fin q hq_surj R hrefl hsymm htrans
          (fun a b hab => hMsub a b ((hq_iff a b).mp hab))
      openRel_contAct := fun {R} hR => by
        obtain ⟨_, _, _, _, M, hM, hMsub⟩ := hR
        refine ⟨fun g => M (p.toFun g), p.continuous M hM, fun g y hg => ?_⟩
        apply hMsub (Gk.mul (p.toFun g) y) y
        rw [inv_mul, Gk.mul_assoc]
        exact openNormal_conj_inv Gk hM y (Gk.openNormal_inv hM hg)
      openRel_univ := ⟨fun _ => trivial, fun {_ _} _ => trivial, fun {_ _ _} _ _ => trivial,
        fun _ {_ _} _ => trivial, ⟨fun _ => True, Gk.openNormal_univ, fun _ _ _ => trivial⟩⟩
      openRel_inter := fun h₁ h₂ => by
        obtain ⟨r1, s1, t1, e1, M₁, hM₁, sub1⟩ := h₁
        obtain ⟨r2, s2, t2, e2, M₂, hM₂, sub2⟩ := h₂
        exact ⟨fun y => ⟨r1 y, r2 y⟩, fun {_ _} h => ⟨s1 h.1, s2 h.2⟩,
          fun {_ _ _} h12 h23 => ⟨t1 h12.1 h23.1, t2 h12.2 h23.2⟩,
          fun k {_ _} h => ⟨e1 k h.1, e2 k h.2⟩,
          ⟨fun x => M₁ x ∧ M₂ x, Gk.openNormal_inter hM₁ hM₂,
            fun a b hab => ⟨sub1 a b hab.1, sub2 a b hab.2⟩⟩⟩
      openRel_superset := fun hR hsub hrefl hsymm htrans heq => by
        obtain ⟨_, _, _, _, M, hM, hMsub⟩ := hR
        refine ⟨hrefl, hsymm, htrans, fun k {_ _} h => ?_,
          ⟨M, hM, fun a b hab => hsub _ _ (hMsub a b hab)⟩⟩
        obtain ⟨g, rfl⟩ := hp_surj k
        exact heq g h
      separated := fun a b hall => by
        apply eq_of_inv_mul_eq_one Gk
        apply Gk.separated
        intro M hM
        have hRM_open : (∀ y, M (Gk.mul (Gk.inv y) y)) ∧
            (∀ {u v}, M (Gk.mul (Gk.inv u) v) → M (Gk.mul (Gk.inv v) u)) ∧
            (∀ {u v w}, M (Gk.mul (Gk.inv u) v) → M (Gk.mul (Gk.inv v) w) →
              M (Gk.mul (Gk.inv u) w)) ∧
            (∀ k {u v}, M (Gk.mul (Gk.inv u) v) →
              M (Gk.mul (Gk.inv (Gk.mul k u)) (Gk.mul k v))) ∧
            ∃ M', Gk.IsOpenNormal M' ∧ ∀ x z, M' (Gk.mul (Gk.inv x) z) →
              M (Gk.mul (Gk.inv x) z) :=
          ⟨fun y => by rw [Gk.inv_mul_cancel]; exact Gk.openNormal_one hM,
           fun h => openNormal_inv_mul_symm Gk hM h,
           fun h1 h2 => openNormal_inv_mul_trans Gk hM h1 h2,
           fun k {_ _} h => by
             rw [inv_mul, Gk.mul_assoc, ← Gk.mul_assoc (Gk.inv k), Gk.inv_mul_cancel, Gk.one_mul]
             exact h,
           ⟨M, hM, fun _ _ h => h⟩⟩
        exact hall (fun u v => M (Gk.mul (Gk.inv u) v)) hRM_open
      complete := fun f hcompat => by
        have hRM_open : ∀ M (hM : Gk.IsOpenNormal M),
            (∀ y, M (Gk.mul (Gk.inv y) y)) ∧
            (∀ {u v}, M (Gk.mul (Gk.inv u) v) → M (Gk.mul (Gk.inv v) u)) ∧
            (∀ {u v w}, M (Gk.mul (Gk.inv u) v) → M (Gk.mul (Gk.inv v) w) →
              M (Gk.mul (Gk.inv u) w)) ∧
            (∀ k {u v}, M (Gk.mul (Gk.inv u) v) →
              M (Gk.mul (Gk.inv (Gk.mul k u)) (Gk.mul k v))) ∧
            ∃ M', Gk.IsOpenNormal M' ∧ ∀ x z, M' (Gk.mul (Gk.inv x) z) →
              M (Gk.mul (Gk.inv x) z) := fun M hM =>
          ⟨fun y => by rw [Gk.inv_mul_cancel]; exact Gk.openNormal_one hM,
           fun h => openNormal_inv_mul_symm Gk hM h,
           fun h1 h2 => openNormal_inv_mul_trans Gk hM h1 h2,
           fun k {_ _} h => by
             rw [inv_mul, Gk.mul_assoc, ← Gk.mul_assoc (Gk.inv k), Gk.inv_mul_cancel, Gk.one_mul]
             exact h,
           ⟨M, hM, fun _ _ h => h⟩⟩
        let fg : (M : Gk.carrier → Prop) → Gk.IsOpenNormal M → Gk.carrier := fun M hM =>
          f (fun u v => M (Gk.mul (Gk.inv u) v)) (hRM_open M hM)
        have hfg_compat : ∀ M₁ (h₁ : Gk.IsOpenNormal M₁) M₂ (h₂ : Gk.IsOpenNormal M₂),
            (∀ x, M₁ x → M₂ x) → M₂ (Gk.mul (Gk.inv (fg M₁ h₁)) (fg M₂ h₂)) :=
          fun M₁ h₁ M₂ h₂ hsub =>
            hcompat _ (hRM_open M₁ h₁) _ (hRM_open M₂ h₂) (fun _ _ h => hsub _ h)
        obtain ⟨y, hy⟩ := Gk.complete fg hfg_compat
        refine ⟨y, fun R hR => ?_⟩
        have ⟨_, _, hRtrans, _, M, hM, hMsub⟩ := hR
        have h1 : R y (fg M hM) := hMsub _ _ (hy M hM)
        have h2 : R (fg M hM) (f R hR) := hcompat _ (hRM_open M hM) R hR hMsub
        exact hRtrans h1 h2 }
  have hconn : IsConnected Y_sep := by
    apply (part2a_connected_iff_transitive G Y_sep).mpr
    refine ⟨⟨Gk.one⟩, fun y₁ y₂ => ?_⟩
    obtain ⟨g, hg⟩ := hp_surj (Gk.mul y₂ (Gk.inv y₁))
    refine ⟨g, ?_⟩
    change Gk.mul (p.toFun g) y₁ = y₂
    rw [hg, Gk.mul_assoc, Gk.inv_mul_cancel, Gk.mul_one]
  have hstab : Stab G Y_sep Gk.one = (fun g => p.toFun g = Gk.one) := by
    funext g
    apply propext
    change Gk.mul (p.toFun g) Gk.one = Gk.one ↔ p.toFun g = Gk.one
    rw [Gk.mul_one]
  have hgal : IsGaloisCovering G Y_sep :=
    (part3b_galois_iff_closedNormal G Y_sep Gk.one hconn).mpr (by rw [hstab]; exact hker)
  let mkRightMul : Gk.carrier → ProFinGMap Y_sep Y_sep := fun k =>
    { toFun := fun y => Gk.mul y (Gk.inv k)
      map_act := fun g y => by
        change Gk.mul (Gk.mul (p.toFun g) y) (Gk.inv k) =
          Gk.mul (p.toFun g) (Gk.mul y (Gk.inv k))
        rw [Gk.mul_assoc]
      continuous := fun R hR => by
        obtain ⟨hrefl, hsymm, htrans, heq, M, hM, hMsub⟩ := hR
        refine ⟨fun y => hrefl _, fun {_ _} h => hsymm h, fun {_ _ _} h1 h2 => htrans h1 h2,
          fun k' {_ _} h => by dsimp only; rw [Gk.mul_assoc, Gk.mul_assoc]; exact heq k' h,
          ⟨M, hM, fun a b hab => hMsub _ _ (openNormal_mul_right_mem Gk hM hab)⟩⟩ }
  let toAut : Gk.carrier → ProFinGAut G Y_sep := fun k =>
    { toFun := mkRightMul k
      invFun := mkRightMul (Gk.inv k)
      left_inv := fun y => by
        dsimp only [mkRightMul]; rw [inv_inv, Gk.mul_assoc, Gk.inv_mul_cancel, Gk.mul_one]
      right_inv := fun y => by
        dsimp only [mkRightMul]; rw [inv_inv, Gk.mul_assoc, mul_inv_cancel, Gk.mul_one] }
  let fromAut : ProFinGAut G Y_sep → Gk.carrier := fun φ => Gk.inv (φ.toFun.toFun Gk.one)
  let e_aut : Gk.carrier ≃ ProFinGAut G Y_sep :=
    { toFun := toAut
      invFun := fromAut
      left_inv := fun k => by
        dsimp only [toAut, fromAut, mkRightMul]
        rw [Gk.one_mul, inv_inv]
      right_inv := fun φ => by
        apply proFinGAut_ext
        apply proFinGMap_unique_on_connected (y₁ := Gk.one) hconn
        dsimp only [toAut, fromAut, mkRightMul]
        rw [Gk.one_mul, inv_inv] }
  refine ⟨hker, Y_sep, Equiv.refl Gk.carrier, e_aut, fun _ _ => rfl, hgal, hstab, fun a b => ?_⟩
  apply proFinGAut_ext
  funext y
  change Gk.mul y (Gk.inv (Gk.mul a b)) = Gk.mul (Gk.mul y (Gk.inv b)) (Gk.inv a)
  rw [inv_mul, ← Gk.mul_assoc]

end Part4

end OMA.S_mo_358124.Proof

theorem OMA.solution : type_of% @OMA.S_mo_358124.main := by
  refine ⟨OMA.S_mo_358124.Proof.part1_discrete_stab_open,
    OMA.S_mo_358124.Proof.part1_cantor_counterexample, ?_, ?_,
    OMA.S_mo_358124.Proof.part4_milne_sep⟩
  · intro G
    exact ⟨OMA.S_mo_358124.Proof.part2a_connected_iff_transitive G,
      OMA.S_mo_358124.Proof.part2b_coset_realizes_closed G,
      fun Y y₀ _ => OMA.S_mo_358124.Proof.part2c_stab_closed G Y y₀,
      OMA.S_mo_358124.Proof.part2d_pointed_morphisms G,
      OMA.S_mo_358124.Proof.part2e_general_morphisms G,
      OMA.S_mo_358124.Proof.part2f_finite_iff_open G⟩
  · intro G
    exact ⟨OMA.S_mo_358124.Proof.part3a_aut_normalizer G,
      OMA.S_mo_358124.Proof.part3b_galois_iff_closedNormal G,
      OMA.S_mo_358124.Proof.part3c_galois_quot G,
      OMA.S_mo_358124.Proof.part3d_universal G⟩
