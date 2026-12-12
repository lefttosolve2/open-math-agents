import OMAStatements.S_mo_440876
import Mathlib

/-! Disproof of mo-440876: the element a b a b c d b a d c d c of the free product of four copies of
C2 is not a product of order-two elements pairwise non-conjugate in the subgroup they generate. -/
namespace OMA.Helpers
open OMA.S_mo_440876

/-! (a) basics -/

/-- the standard generator -/
def m4408sig (n : ℕ) (i : Fin n) : FreeC2 n :=
  Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2))

theorem m4408_c2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  induction x using Multiplicative.rec with
  | ofAdd a =>
    have : a = 0 ∨ a = 1 := by revert a; decide
    rcases this with rfl | rfl
    · left; rfl
    · right; rfl

theorem m4408sig_mul_self (n : ℕ) (i : Fin n) : m4408sig n i * m4408sig n i = 1 := by
  unfold m4408sig
  rw [← map_mul]
  have : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
  rw [this, map_one]

/-- homomorphism out of C2 sending the generator to an involution -/
def m4408c2hom {K : Type*} [Group K] (k : K) (hk : k * k = 1) :
    Multiplicative (ZMod 2) →* K :=
  MonoidHom.mk' (fun x => if Multiplicative.toAdd x = 0 then 1 else k) (by
    intro a b
    rcases m4408_c2_cases a with rfl | rfl <;> rcases m4408_c2_cases b with rfl | rfl
    all_goals first
      | (simp; done)
      | (rw [show (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 1
            from by decide]; simp [hk]))

theorem m4408c2hom_gen {K : Type*} [Group K] (k : K) (hk : k * k = 1) :
    m4408c2hom k hk (Multiplicative.ofAdd (1 : ZMod 2)) = k := by
  simp [m4408c2hom]

/-- homomorphism out of FreeC2 n from involutions -/
def m4408lift {n : ℕ} {K : Type*} [Group K] (k : Fin n → K) (hk : ∀ i, k i * k i = 1) :
    FreeC2 n →* K :=
  Monoid.CoprodI.lift (fun i => m4408c2hom (k i) (hk i))

theorem m4408lift_sig {n : ℕ} {K : Type*} [Group K] (k : Fin n → K) (hk : ∀ i, k i * k i = 1)
    (i : Fin n) : m4408lift k hk (m4408sig n i) = k i := by
  simp [m4408lift, m4408sig, Monoid.CoprodI.lift_of, m4408c2hom_gen]

/-- every element is a product of generators -/
theorem m4408_induction {n : ℕ} {motive : FreeC2 n → Prop} (g : FreeC2 n) (one : motive 1)
    (mul : ∀ i x, motive x → motive (m4408sig n i * x)) : motive g := by
  induction g using Monoid.CoprodI.induction_left with
  | one => exact one
  | mul m x ih =>
    rcases m4408_c2_cases m with rfl | rfl
    · simpa using ih
    · exact mul _ x ih

section cert
variable {G X A : Type*} [Group G] [AddCommGroup A]

/-- skew-product involution (x, v) -> (pi x, v + c x) -/
def m4408skew (pi : X → X) (c : X → A) (h : ∀ x, pi (pi x) = x ∧ c (pi x) + c x = 0) :
    Equiv.Perm (X × A) where
  toFun p := (pi p.1, p.2 + c p.1)
  invFun p := (pi p.1, p.2 + c p.1)
  left_inv p := by
    obtain ⟨h1, h2⟩ := h p.1
    have h2' : c p.1 + c (pi p.1) = 0 := by rw [add_comm]; exact h2
    ext
    · simp [h1]
    · simp [add_assoc, h2']
  right_inv p := by
    obtain ⟨h1, h2⟩ := h p.1
    have h2' : c p.1 + c (pi p.1) = 0 := by rw [add_comm]; exact h2
    ext
    · simp [h1]
    · simp [add_assoc, h2']

theorem m4408skew_sq (pi : X → X) (c : X → A) (h : ∀ x, pi (pi x) = x ∧ c (pi x) + c x = 0) :
    m4408skew pi c h * m4408skew pi c h = 1 := by
  ext p
  · obtain ⟨h1, h2⟩ := h p.1
    rw [Equiv.Perm.mul_apply]
    show pi (pi p.1) = ((1 : Equiv.Perm (X × A)) p).1
    simp [h1]
  · obtain ⟨h1, h2⟩ := h p.1
    rw [Equiv.Perm.mul_apply]
    show p.2 + c p.1 + c (pi p.1) = ((1 : Equiv.Perm (X × A)) p).2
    rw [add_assoc, add_comm (c p.1), h2]
    simp

end cert

/-- the action of FreeC2 n built from skew involutions -/
def m4408theta {n : ℕ} {X A : Type*} [AddCommGroup A] (pi : Fin n → X → X) (c : Fin n → X → A)
    (h : ∀ i x, pi i (pi i x) = x ∧ c i (pi i x) + c i x = 0) :
    FreeC2 n →* Equiv.Perm (X × A) :=
  m4408lift (fun i => m4408skew (pi i) (c i) (h i)) (fun i => m4408skew_sq _ _ _)

/-- the property of the statement for a list -/
def m4408good {G : Type*} [Group G] (l : List G) : Prop :=
  (∀ s ∈ l, orderOf s = 2) ∧
    ∀ i j : Fin l.length, i ≠ j →
      ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j

def m4408tpi : Fin 2 → Fin 2 → Fin 2 := ![fun x => x, fun x => 1 - x]
def m4408tc : Fin 2 → Fin 2 → ZMod 2 × ZMod 2 := ![![(1, 0), (0, 1)], fun _ => 0]

section deletion
variable {n : ℕ} {X : Type*} [DecidableEq X]

/-- cocycle: indicator of the fixed pair (x, i) -/
def m4408coc (pi : Fin n → X → X) (i : Fin n) (x : X) : X × Fin n → ZMod 2 :=
  if pi i x = x then Pi.single (x, i) 1 else 0

theorem m4408coc_h (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) :
    ∀ i x, pi i (pi i x) = x ∧ m4408coc pi i (pi i x) + m4408coc pi i x = 0 := by
  intro i x
  refine ⟨hpi i x, ?_⟩
  unfold m4408coc
  by_cases hx : pi i x = x
  · rw [hx, if_pos hx]
    ext y
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  · have hx' : pi i (pi i x) ≠ pi i x := by rw [hpi]; exact fun h => hx h.symm
    rw [if_neg hx, if_neg hx', add_zero]

/-- the action used by the deletion certificate -/
def m4408thD (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) :
    FreeC2 n →* Equiv.Perm (X × (X × Fin n → ZMod 2)) :=
  m4408theta pi (m4408coc pi) (m4408coc_h pi hpi)

/-- product of the flagged word -/
def m4408wprod : List (Fin n × Bool) → FreeC2 n
  | [] => 1
  | a :: W => m4408sig n a.1 * m4408wprod W

/-- product of the kept letters -/
def m4408kept : List (Fin n × Bool) → FreeC2 n
  | [] => 1
  | (i, true) :: W => m4408kept W
  | (i, false) :: W => m4408sig n i * m4408kept W

/-- the list elements: reflections at the deleted letters, p = kept prefix -/
def m4408refls (p : FreeC2 n) : List (Fin n × Bool) → List (FreeC2 n)
  | [] => []
  | (i, true) :: W => (p * m4408sig n i * p⁻¹) :: m4408refls p W
  | (i, false) :: W => m4408refls (p * m4408sig n i) W

/-- the conjugators of the list elements -/
def m4408conjs (p : FreeC2 n) : List (Fin n × Bool) → List (FreeC2 n × Fin n)
  | [] => []
  | (i, true) :: W => (p, i) :: m4408conjs p W
  | (i, false) :: W => m4408conjs (p * m4408sig n i) W

end deletion

/-! (f) reduced words -/

section words
variable {n : ℕ}

/-- product of a letter list -/
def m4408lp (L : List (Fin n)) : FreeC2 n := (L.map (m4408sig n)).prod

/-- the normal form word attached to a reduced letter list -/
def m4408wd (L : List (Fin n)) (h : L.IsChain (· ≠ ·)) :
    Monoid.CoprodI.Word (fun _ : Fin n => Multiplicative (ZMod 2)) where
  toList := L.map (fun i => ⟨i, Multiplicative.ofAdd (1 : ZMod 2)⟩)
  ne_one := by
    intro l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
  chain_ne := (List.isChain_map _).mpr h

theorem m4408wd_prod (L : List (Fin n)) (h : L.IsChain (· ≠ ·)) :
    (m4408wd L h).prod = m4408lp L := by
  unfold Monoid.CoprodI.Word.prod m4408wd m4408lp
  rw [List.map_map]
  rfl

/-- reduced letter lists with the same product are equal -/
theorem m4408red_inj (L L' : List (Fin n)) (h : L.IsChain (· ≠ ·)) (h' : L'.IsChain (· ≠ ·))
    (e : m4408lp L = m4408lp L') : L = L' := by
  have : m4408wd L h = m4408wd L' h' := by
    apply Monoid.CoprodI.Word.equiv.symm.injective
    change (m4408wd L h).prod = (m4408wd L' h').prod
    rw [m4408wd_prod, m4408wd_prod, e]
  have e2 := congrArg Monoid.CoprodI.Word.toList this
  simp only [m4408wd] at e2
  exact List.map_injective_iff.mpr (fun a b hab => by
    have := congrArg Sigma.fst hab
    simpa using this) e2

theorem m4408red_ne_one (L : List (Fin n)) (h : L.IsChain (· ≠ ·)) (hne : L ≠ []) :
    m4408lp L ≠ 1 := by
  intro e
  exact hne (m4408red_inj L [] h List.isChain_nil (by rw [e]; rfl))

theorem m4408lp_cons (i : Fin n) (L : List (Fin n)) : m4408lp (i :: L) = m4408sig n i * m4408lp L := by
  simp [m4408lp]

theorem m4408lp_append (L L' : List (Fin n)) : m4408lp (L ++ L') = m4408lp L * m4408lp L' := by
  simp [m4408lp]

/-- every element has a reduced word -/
theorem m4408_exists_red (g : FreeC2 n) : ∃ L : List (Fin n), L.IsChain (· ≠ ·) ∧ m4408lp L = g := by
  induction g using m4408_induction with
  | one => exact ⟨[], List.isChain_nil, rfl⟩
  | mul i x ih =>
    obtain ⟨L, hL, rfl⟩ := ih
    cases L with
    | nil => exact ⟨[i], List.isChain_singleton _, by simp [m4408lp]⟩
    | cons j L =>
      by_cases hij : i = j
      · subst hij
        refine ⟨L, hL.tail, ?_⟩
        rw [m4408lp_cons, ← mul_assoc, m4408sig_mul_self, one_mul]
      · exact ⟨i :: j :: L, List.isChain_cons_cons.mpr ⟨hij, hL⟩, rfl⟩

end words

/-! (g) transport of good lists along injective homomorphisms (e.g. a subgroup embedding) -/

section walks
variable {n : ℕ} {X : Type*} [DecidableEq X]

/-- walk of a letter list through the involutions pi (first letter first) -/
def m4408walk (pi : Fin n → X → X) (x : X) : List (Fin n) → X
  | [] => x
  | i :: L => m4408walk pi (pi i x) L

/-- kept-prefix letter lists of the deleted positions, with the deleted letter -/
def m4408conjL (P : List (Fin n)) : List (Fin n × Bool) → List (List (Fin n) × Fin n)
  | [] => []
  | (i, true) :: W => (P, i) :: m4408conjL P W
  | (i, false) :: W => m4408conjL (P ++ [i]) W

/-- the billiard on a set R: move along the edge if both ends lie in R, else stay -/
def m4408bil (R : Set (FreeC2 n)) [DecidablePred (· ∈ R)] (i : Fin n) (v : FreeC2 n) : FreeC2 n :=
  if v ∈ R ∧ v * m4408sig n i ∈ R then v * m4408sig n i else v

end walks

/-! PHASE 2: the disproof (plan.md, counterexample w = ababcdbadcdc in W_4) -/

section disproof
variable {n : ℕ}

/-! free reduction -/

def m4408rd : List (Fin n) → List (Fin n)
  | [] => []
  | x :: L =>
    match m4408rd L with
    | [] => [x]
    | y :: M => if x = y then M else x :: y :: M

theorem m4408rd_spec (L : List (Fin n)) :
    (m4408rd L).IsChain (· ≠ ·) ∧ m4408lp (m4408rd L) = m4408lp L := by
  induction L with
  | nil => exact ⟨List.isChain_nil, rfl⟩
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [m4408rd]
    split
    · rename_i h
      rw [h] at h1 h2
      exact ⟨List.isChain_singleton _, by rw [m4408lp_cons x L, ← h2, m4408lp_cons]⟩
    · rename_i y M h
      rw [h] at h1 h2
      split_ifs with hxy
      · subst hxy
        refine ⟨h1.tail, ?_⟩
        rw [m4408lp_cons x L, ← h2, m4408lp_cons, ← mul_assoc, m4408sig_mul_self, one_mul]
      · exact ⟨List.isChain_cons_cons.mpr ⟨hxy, h1⟩, by rw [m4408lp_cons x L, ← h2, m4408lp_cons]⟩

theorem m4408lp_rd (L : List (Fin n)) : m4408lp (m4408rd L) = m4408lp L := (m4408rd_spec L).2

theorem m4408rd_ne (L : List (Fin n)) (h : m4408lp L = 1) : m4408rd L = [] := by
  by_contra hne
  exact m4408red_ne_one _ (m4408rd_spec L).1 hne (by rw [m4408lp_rd, h])

theorem m4408lp_reverse (L : List (Fin n)) : m4408lp L.reverse = (m4408lp L)⁻¹ := by
  induction L with
  | nil => simp [m4408lp]
  | cons x L ih =>
    have hinv : (m4408sig n x)⁻¹ = m4408sig n x := inv_eq_of_mul_eq_one_right (m4408sig_mul_self n x)
    rw [List.reverse_cons, m4408lp_append, ih, m4408lp_cons x L, mul_inv_rev, hinv]
    simp [m4408lp]

/-! Lemma A: elements of order two are reflections -/

theorem m4408_refl_list : ∀ (k : ℕ) (L : List (Fin n)), L.length = k → L.IsChain (· ≠ ·) →
    m4408lp L * m4408lp L = 1 → L ≠ [] → ∃ (p : FreeC2 n) (i : Fin n), m4408lp L = p⁻¹ * m4408sig n i * p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro L hlen hL hsq hne
    obtain ⟨i, L1, rfl⟩ : ∃ i L1, L = i :: L1 := by
      cases L with
      | nil => exact absurd rfl hne
      | cons i L1 => exact ⟨i, L1, rfl⟩
    rcases List.eq_nil_or_concat L1 with h0 | ⟨M, j, hM⟩
    · subst h0
      exact ⟨1, i, by simp [m4408lp]⟩
    · rw [List.concat_eq_append] at hM
      subst hM
      by_cases hij : i = j
      · subst hij
        have hMr : M.IsChain (· ≠ ·) := (List.isChain_append.mp hL.tail).1
        have hMne : M ≠ [] := by
          rintro rfl
          have := List.isChain_cons_cons.mp hL
          exact this.1 rfl
        have hinv : (m4408sig n i)⁻¹ = m4408sig n i :=
          inv_eq_of_mul_eq_one_right (m4408sig_mul_self n i)
        have hLe : m4408lp (i :: (M ++ [i])) = m4408sig n i * m4408lp M * m4408sig n i := by
          rw [m4408lp_cons, m4408lp_append]; simp [m4408lp, mul_assoc]
        have hsq' : m4408lp M * m4408lp M = 1 := by
          rw [hLe] at hsq
          have hss := m4408sig_mul_self n i
          calc m4408lp M * m4408lp M
              = m4408sig n i * m4408sig n i * m4408lp M * (m4408sig n i * m4408sig n i) * m4408lp M *
                  (m4408sig n i * m4408sig n i) := by rw [hss]; group
            _ = m4408sig n i * (m4408sig n i * m4408lp M * m4408sig n i *
                  (m4408sig n i * m4408lp M * m4408sig n i)) * m4408sig n i := by group
            _ = 1 := by rw [hsq, mul_one, hss]
        obtain ⟨p, k', hp⟩ := ih M.length (by simp at hlen; omega) M rfl hMr hsq' hMne
        refine ⟨p * m4408sig n i, k', ?_⟩
        rw [hLe, hp, mul_inv_rev, hinv]
        group
      · exfalso
        have hc : (i :: (M ++ [j]) ++ i :: (M ++ [j])).IsChain (· ≠ ·) := by
          rw [List.isChain_append]
          refine ⟨hL, hL, ?_⟩
          intro x hx y hy
          have hx' : x = j := by
            have h3 : (i :: (M ++ [j])).getLast? = some j := List.getLast?_concat (l := i :: M)
            rw [h3] at hx; exact (Option.some.inj hx).symm
          simp at hy
          rw [hx', ← hy]
          exact fun h => hij h.symm
        exact m4408red_ne_one _ hc (by simp) (by rw [m4408lp_append]; exact hsq)

theorem m4408_refl_of_order (s : FreeC2 n) (h : orderOf s = 2) :
    ∃ (p : FreeC2 n) (i : Fin n), s = p⁻¹ * m4408sig n i * p := by
  obtain ⟨L, hL, rfl⟩ := m4408_exists_red s
  have hsq : m4408lp L * m4408lp L = 1 := by
    have := pow_orderOf_eq_one (m4408lp L)
    rw [h, pow_two] at this
    exact this
  have hne : L ≠ [] := by
    rintro rfl
    have : orderOf (m4408lp ([] : List (Fin n))) = 1 := by simp [m4408lp]
    rw [this] at h; exact absurd h (by norm_num)
  exact m4408_refl_list L.length L rfl hL hsq hne

end disproof

/-! Lemma B: the fold along the walls of a subgroup -/

section fold
variable {n : ℕ} (H : Subgroup (FreeC2 n))

open Classical in
/-- bounce if the wall between q and sig i * q lies in H -/
noncomputable def m4408F (i : Fin n) (q : FreeC2 n) : FreeC2 n :=
  if q⁻¹ * m4408sig n i * q ∈ H then q else m4408sig n i * q

theorem m4408F_bounce (i : Fin n) (q : FreeC2 n) (h : q⁻¹ * m4408sig n i * q ∈ H) :
    m4408F H i q = q := by
  unfold m4408F; rw [if_pos h]

theorem m4408F_inside (i : Fin n) (q : FreeC2 n) (h : q⁻¹ * m4408sig n i * q ∉ H) :
    m4408F H i q = m4408sig n i * q := by
  unfold m4408F; rw [if_neg h]

theorem m4408F_invol (i : Fin n) : Function.Involutive (m4408F H i) := by
  intro q
  have hinv : (m4408sig n i)⁻¹ = m4408sig n i := inv_eq_of_mul_eq_one_right (m4408sig_mul_self n i)
  by_cases h : q⁻¹ * m4408sig n i * q ∈ H
  · rw [m4408F_bounce H i q h, m4408F_bounce H i q h]
  · rw [m4408F_inside H i q h]
    have h2 : (m4408sig n i * q)⁻¹ * m4408sig n i * (m4408sig n i * q) ∉ H := by
      have : (m4408sig n i * q)⁻¹ * m4408sig n i * (m4408sig n i * q) = q⁻¹ * m4408sig n i * q := by
        rw [mul_inv_rev, hinv]
        calc q⁻¹ * m4408sig n i * m4408sig n i * (m4408sig n i * q)
            = q⁻¹ * (m4408sig n i * m4408sig n i) * m4408sig n i * q := by group
          _ = q⁻¹ * m4408sig n i * q := by rw [m4408sig_mul_self]; group
      rw [this]; exact h
    rw [m4408F_inside H i _ h2, ← mul_assoc, m4408sig_mul_self, one_mul]

/-- the folded action -/
noncomputable def m4408phi : FreeC2 n →* Equiv.Perm (FreeC2 n) :=
  m4408lift (fun i => (m4408F_invol H i).toPerm) (fun i => by
    ext q; simp [Equiv.Perm.mul_apply, m4408F_invol H i q])

theorem m4408phi_sig (i : Fin n) (q : FreeC2 n) : m4408phi H (m4408sig n i) q = m4408F H i q := by
  simp [m4408phi, m4408lift_sig]

/-- (B1) -/
theorem m4408phi_B1 (g : FreeC2 n) : ∀ q, (g * q)⁻¹ * m4408phi H g q ∈ H := by
  induction g using m4408_induction with
  | one => intro q; simp
  | mul i x ih =>
    intro q
    have hinv : (m4408sig n i)⁻¹ = m4408sig n i := inv_eq_of_mul_eq_one_right (m4408sig_mul_self n i)
    rw [map_mul, Equiv.Perm.mul_apply, m4408phi_sig]
    set r := m4408phi H x q with hr
    have hx := ih q
    by_cases hb : r⁻¹ * m4408sig n i * r ∈ H
    · rw [m4408F_bounce H i r hb]
      have : (m4408sig n i * x * q)⁻¹ * r = ((x * q)⁻¹ * r) * (r⁻¹ * m4408sig n i * r) := by
        rw [mul_assoc, mul_inv_rev, hinv]; group
      rw [this]; exact H.mul_mem hx hb
    · rw [m4408F_inside H i r hb]
      have : (m4408sig n i * x * q)⁻¹ * (m4408sig n i * r) = (x * q)⁻¹ * r := by
        rw [mul_assoc, mul_inv_rev, hinv]
        calc (x * q)⁻¹ * m4408sig n i * (m4408sig n i * r)
            = (x * q)⁻¹ * (m4408sig n i * m4408sig n i) * r := by group
          _ = (x * q)⁻¹ * r := by rw [m4408sig_mul_self]; group
      rw [this]; exact hx

/-- (B2) a reflection lying in H fixes the base point -/
theorem m4408phi_B2 (p : FreeC2 n) (i : Fin n) (ht : p⁻¹ * m4408sig n i * p ∈ H) :
    m4408phi H (p⁻¹ * m4408sig n i * p) 1 = 1 := by
  set q := m4408phi H p 1 with hq
  have h1 : p⁻¹ * q ∈ H := by have := m4408phi_B1 H p 1; rwa [mul_one] at this
  have hw : q⁻¹ * m4408sig n i * q ∈ H := by
    have : q⁻¹ * m4408sig n i * q = (p⁻¹ * q)⁻¹ * (p⁻¹ * m4408sig n i * p) * (p⁻¹ * q) := by group
    rw [this]
    exact H.mul_mem (H.mul_mem (H.inv_mem h1) ht) h1
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hq, m4408phi_sig,
    m4408F_bounce H i q hw, hq]
  show (m4408phi H p⁻¹ * m4408phi H p) 1 = 1
  rw [← map_mul, inv_mul_cancel, (m4408phi H).map_one]
  rfl

/-- the stabilizer of the base point -/
def m4408stab : Subgroup (FreeC2 n) where
  carrier := {g | m4408phi H g 1 = 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, ha]

/-- (B3) for a list of order-two elements: the product fixes the base point under the fold of
the subgroup the list generates -/
theorem m4408_fold_fix (l : List (FreeC2 n)) (hl : ∀ s ∈ l, orderOf s = 2) :
    m4408phi (Subgroup.closure {x | x ∈ l}) l.prod 1 = 1 := by
  have hle : Subgroup.closure {x | x ∈ l} ≤ m4408stab (Subgroup.closure {x | x ∈ l}) := by
    rw [Subgroup.closure_le]
    intro s hs
    obtain ⟨p, i, hp⟩ := m4408_refl_of_order s (hl s hs)
    have hmem : s ∈ Subgroup.closure {x | x ∈ l} := Subgroup.subset_closure hs
    show m4408phi _ s 1 = 1
    rw [hp] at hmem ⊢
    exact m4408phi_B2 _ p i hmem
  exact hle (Subgroup.list_prod_mem _ (fun x hx => Subgroup.subset_closure hx))

end fold

/-! Lemma C: the folded path of w (finite search) -/

section dfs
variable {n : ℕ}

/-- search over bounce/inside choices, processing the reversed word; true = every consistent
branch ends with a non-trivial point or with all generators among the bounce walls -/
def m4408dfs : List (Fin n) → List (Fin n) → List (List (Fin n)) → List (List (Fin n)) → Bool
  | [], K, bw, _ => (m4408rd K != []) || (List.finRange n).all (fun i => decide ([i] ∈ bw))
  | x :: Y, K, bw, iw =>
    (decide (m4408rd (K.reverse ++ [x] ++ K) ∈ iw) ||
        m4408dfs Y K (m4408rd (K.reverse ++ [x] ++ K) :: bw) iw) &&
      (decide (m4408rd (K.reverse ++ [x] ++ K) ∈ bw) ||
        m4408dfs Y (x :: K) bw (m4408rd (K.reverse ++ [x] ++ K) :: iw))

theorem m4408wall (K : List (Fin n)) (x : Fin n) :
    m4408lp (m4408rd (K.reverse ++ [x] ++ K)) = (m4408lp K)⁻¹ * m4408sig n x * m4408lp K := by
  rw [m4408lp_rd, m4408lp_append, m4408lp_append, m4408lp_reverse]
  simp [m4408lp]

theorem m4408dfs_sound (H : Subgroup (FreeC2 n)) : ∀ (Y K : List (Fin n)) (bw iw : List (List (Fin n))),
    m4408dfs Y K bw iw = true → (∀ u ∈ bw, m4408lp u ∈ H) → (∀ u ∈ iw, m4408lp u ∉ H) →
    m4408phi H (m4408lp Y.reverse) (m4408lp K) = 1 → ∀ i, m4408sig n i ∈ H := by
  intro Y
  induction Y with
  | nil =>
    intro K bw iw hd hb _ hphi i
    simp only [List.reverse_nil] at hphi
    have hK : m4408lp K = 1 := by
      have : m4408phi H (m4408lp ([] : List (Fin n))) = 1 := by
        show m4408phi H 1 = 1; exact map_one _
      rw [this] at hphi; exact hphi
    have hr := m4408rd_ne K hK
    simp only [m4408dfs, hr, bne_self_eq_false, Bool.false_or, List.all_eq_true,
      decide_eq_true_eq] at hd
    have := hb _ (hd i (List.mem_finRange i))
    simpa [m4408lp] using this
  | cons x Y ih =>
    intro K bw iw hd hb hi hphi
    simp only [m4408dfs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
    obtain ⟨hd1, hd2⟩ := hd
    have hrev : m4408lp (x :: Y).reverse = m4408lp Y.reverse * m4408sig n x := by
      rw [List.reverse_cons, m4408lp_append]; simp [m4408lp]
    rw [hrev, map_mul, Equiv.Perm.mul_apply, m4408phi_sig] at hphi
    by_cases hw : (m4408lp K)⁻¹ * m4408sig n x * m4408lp K ∈ H
    · rw [m4408F_bounce H x _ hw] at hphi
      rcases hd1 with h | h
      · exact absurd (by rw [m4408wall]; exact hw) (hi _ h)
      · apply ih K _ iw h _ hi hphi
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [m4408wall]; exact hw
        · exact hb u hu
    · rw [m4408F_inside H x _ hw] at hphi
      rcases hd2 with h | h
      · exact absurd (by have := hb _ h; rwa [m4408wall] at this) hw
      · apply ih (x :: K) bw _ h hb _ (by rw [m4408lp_cons]; exact hphi)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [m4408wall]; exact hw
        · exact hi u hu

end dfs

/-! the counterexample word -/

def m4408wL : List (Fin 4) := [0, 1, 0, 1, 2, 3, 1, 0, 3, 2, 3, 2]

theorem m4408dfs_w : m4408dfs m4408wL.reverse [] [] [] = true := by decide +kernel

/-- Lemma C: if the fold of H fixes 1 along w then H contains all generators -/
theorem m4408_lemmaC (H : Subgroup (FreeC2 4)) (h : m4408phi H (m4408lp m4408wL) 1 = 1) :
    ∀ i, m4408sig 4 i ∈ H := by
  apply m4408dfs_sound H m4408wL.reverse [] [] [] m4408dfs_w (by simp) (by simp)
  rw [List.reverse_reverse]
  exact h

/-! Lemma D: the full case, via S4 -/

def m4408ks : Fin 4 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 2 3, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 0 3]

theorem m4408ks_sq : ∀ i, m4408ks i * m4408ks i = 1 := by
  intro i; fin_cases i <;> exact Equiv.swap_mul_self _ _

/-- the homomorphism to S4 -/
noncomputable def m4408rho : FreeC2 4 →* Equiv.Perm (Fin 4) := m4408lift m4408ks m4408ks_sq

theorem m4408lift_lp {n : ℕ} {K : Type*} [Group K] (k : Fin n → K) (hk : ∀ i, k i * k i = 1)
    (L : List (Fin n)) : m4408lift k hk (m4408lp L) = (L.map k).prod := by
  induction L with
  | nil => simp [m4408lp]
  | cons x L ih => rw [m4408lp_cons, map_mul, m4408lift_sig, ih]; simp

theorem m4408rho_w : m4408rho (m4408lp m4408wL) = 1 := by
  unfold m4408rho
  rw [m4408lift_lp]
  decide

theorem m4408ks_swap : ∀ i, ∃ u v : Fin 4, u ≠ v ∧ m4408ks i = Equiv.swap u v := by
  intro i; fin_cases i
  · exact ⟨2, 3, by decide, rfl⟩
  · exact ⟨1, 2, by decide, rfl⟩
  · exact ⟨2, 3, by decide, rfl⟩
  · exact ⟨0, 3, by decide, rfl⟩

theorem m4408rho_refl (p : FreeC2 4) (i : Fin 4) :
    ∃ u v : Fin 4, u ≠ v ∧ m4408rho (p⁻¹ * m4408sig 4 i * p) = Equiv.swap u v := by
  obtain ⟨u, v, huv, hk⟩ := m4408ks_swap i
  refine ⟨(m4408rho p)⁻¹ u, (m4408rho p)⁻¹ v, fun h => huv ((m4408rho p)⁻¹.injective h), ?_⟩
  rw [Equiv.swap_apply_apply, inv_inv, map_mul, map_mul, map_inv]
  unfold m4408rho
  rw [m4408lift_sig, hk]

/-- invariant sets as subgroups -/
def m4408inv (S : Fin 4 → Bool) : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {π | ∀ x, S (π x) = S x}
  mul_mem' := by
    intro a b ha hb x
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [Equiv.Perm.mul_apply, ha, hb]
  one_mem' := by intro x; rfl
  inv_mem' := by
    intro a ha x
    simp only [Set.mem_ofPred_eq] at ha
    rw [← ha (a⁻¹ x), ← Equiv.Perm.mul_apply, mul_inv_cancel]
    rfl

def m4408tr : Fin 6 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3]

theorem m4408trn : ∀ u v : Fin 4, u ≠ v → ∃ t, Equiv.swap u v = m4408tr t := by decide

/-- nontrivial Bool vector -/
def m4408nt (b0 b1 b2 b3 : Bool) : Bool := (b0 || b1 || b2 || b3) && !(b0 && b1 && b2 && b3)

theorem m4408fin1 : ∀ t1 : Fin 6, m4408tr t1 = 1 → False := by decide

theorem m4408fin2 : ∀ t1 t2 : Fin 6, m4408tr t1 * m4408tr t2 = 1 →
    ∃ b0 b1 b2 b3 : Bool, m4408nt b0 b1 b2 b3 = true ∧
      ∀ x, ![b0, b1, b2, b3] (m4408tr t1 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (m4408tr t2 x) = ![b0, b1, b2, b3] x := by
  decide +kernel

theorem m4408fin3 : ∀ t1 t2 t3 : Fin 6, m4408tr t1 * (m4408tr t2 * m4408tr t3) = 1 → False := by
  decide +kernel

theorem m4408fin4 : ∀ t1 t2 t3 t4 : Fin 6, m4408tr t1 * (m4408tr t2 * (m4408tr t3 * m4408tr t4)) = 1 →
    ∃ b0 b1 b2 b3 : Bool, m4408nt b0 b1 b2 b3 = true ∧
      ∀ x, ![b0, b1, b2, b3] (m4408tr t1 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (m4408tr t2 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (m4408tr t3 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (m4408tr t4 x) = ![b0, b1, b2, b3] x := by
  decide +kernel

theorem m4408fin_final : ∀ b0 b1 b2 b3 : Bool, m4408nt b0 b1 b2 b3 = true →
    ¬ ∀ x, ![b0, b1, b2, b3] (Equiv.swap 2 3 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (Equiv.swap 1 2 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (Equiv.swap 0 3 x) = ![b0, b1, b2, b3] x := by
  decide

theorem m4408_all_mem {n : ℕ} {K : Subgroup (FreeC2 n)} (h : ∀ i, m4408sig n i ∈ K) (g : FreeC2 n) :
    g ∈ K := by
  induction g using m4408_induction with
  | one => exact K.one_mem
  | mul i x ih => exact K.mul_mem (h i) ih

theorem m4408_rho_tr (s : FreeC2 4) (hs : orderOf s = 2) : ∃ t, m4408rho s = m4408tr t := by
  obtain ⟨p, i, rfl⟩ := m4408_refl_of_order s hs
  obtain ⟨u, v, huv, h⟩ := m4408rho_refl p i
  obtain ⟨t, ht⟩ := m4408trn u v huv
  exact ⟨t, h.trans ht⟩

theorem m4408rho_sig (i : Fin 4) : m4408rho (m4408sig 4 i) = m4408ks i := by
  unfold m4408rho; rw [m4408lift_sig]

theorem m4408_lemmaD (l : List (FreeC2 4)) (hl : ∀ s ∈ l, orderOf s = 2)
    (hprod : m4408rho l.prod = 1) (htop : ∀ i, m4408sig 4 i ∈ Subgroup.closure {x | x ∈ l})
    (hconj : ∀ i j : Fin l.length, i ≠ j →
      ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j) : False := by
  have hall := m4408_all_mem htop
  choose P I hPI using (fun m : Fin l.length => m4408_refl_of_order (l.get m) (hl _ (List.get_mem l m)))
  have hinj : Function.Injective I := by
    intro m m' h
    by_contra hne
    apply hconj m m' hne
    refine ⟨(P m')⁻¹ * P m, hall _, ?_⟩
    rw [hPI m, hPI m', h]
    group
  have hlen : l.length ≤ 4 := by
    have := Fintype.card_le_of_injective I hinj
    simpa using this
  have htr : ∀ s ∈ l, ∃ t, m4408rho s = m4408tr t := fun s hs => m4408_rho_tr s (hl s hs)
  have key : ∃ b0 b1 b2 b3 : Bool, m4408nt b0 b1 b2 b3 = true ∧
      ∀ s ∈ l, ∀ x, ![b0, b1, b2, b3] (m4408rho s x) = ![b0, b1, b2, b3] x := by
    clear hconj hPI hinj htop hall hl
    rcases l with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, l'⟩⟩⟩⟩⟩
    · exact ⟨true, false, false, false, rfl, by simp⟩
    · obtain ⟨t1, h1⟩ := htr s1 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one, h1] at hprod
      exact (m4408fin1 t1 hprod).elim
    · obtain ⟨t1, h1⟩ := htr s1 (by simp)
      obtain ⟨t2, h2⟩ := htr s2 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one, map_mul, h1, h2] at hprod
      obtain ⟨b0, b1, b2, b3, hn, hinv⟩ := m4408fin2 t1 t2 hprod
      refine ⟨b0, b1, b2, b3, hn, ?_⟩
      intro s hs x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rw [h1]; exact (hinv x).1
      · rw [h2]; exact (hinv x).2
    · obtain ⟨t1, h1⟩ := htr s1 (by simp)
      obtain ⟨t2, h2⟩ := htr s2 (by simp)
      obtain ⟨t3, h3⟩ := htr s3 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one, map_mul, h1, h2, h3] at hprod
      exact (m4408fin3 t1 t2 t3 hprod).elim
    · obtain ⟨t1, h1⟩ := htr s1 (by simp)
      obtain ⟨t2, h2⟩ := htr s2 (by simp)
      obtain ⟨t3, h3⟩ := htr s3 (by simp)
      obtain ⟨t4, h4⟩ := htr s4 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one, map_mul, h1, h2, h3, h4] at hprod
      obtain ⟨b0, b1, b2, b3, hn, hinv⟩ := m4408fin4 t1 t2 t3 t4 hprod
      refine ⟨b0, b1, b2, b3, hn, ?_⟩
      intro s hs x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · rw [h1]; exact (hinv x).1
      · rw [h2]; exact (hinv x).2.1
      · rw [h3]; exact (hinv x).2.2.1
      · rw [h4]; exact (hinv x).2.2.2
    · simp at hlen; omega
  obtain ⟨b0, b1, b2, b3, hn, hS⟩ := key
  have hle : Subgroup.closure {x | x ∈ l} ≤ (m4408inv ![b0, b1, b2, b3]).comap m4408rho := by
    rw [Subgroup.closure_le]
    intro s hs
    exact hS s hs
  have e0 : ∀ x, ![b0, b1, b2, b3] (m4408rho (m4408sig 4 0) x) = ![b0, b1, b2, b3] x := hle (htop 0)
  have e1 : ∀ x, ![b0, b1, b2, b3] (m4408rho (m4408sig 4 1) x) = ![b0, b1, b2, b3] x := hle (htop 1)
  have e3 : ∀ x, ![b0, b1, b2, b3] (m4408rho (m4408sig 4 3) x) = ![b0, b1, b2, b3] x := hle (htop 3)
  rw [m4408rho_sig] at e0 e1 e3
  exact m4408fin_final b0 b1 b2 b3 hn (fun x => ⟨e0 x, e1 x, e3 x⟩)

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440876.main) := by
  intro h
  obtain ⟨l, hl, hprod, hconj⟩ := h 4 (OMA.Helpers.m4408lp OMA.Helpers.m4408wL)
  have hfix := OMA.Helpers.m4408_fold_fix l hl
  rw [hprod] at hfix
  exact OMA.Helpers.m4408_lemmaD l hl (by rw [hprod]; exact OMA.Helpers.m4408rho_w)
    (OMA.Helpers.m4408_lemmaC _ hfix) hconj
