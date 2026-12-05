import OMAStatements.S_mo_90923
import Mathlib.Tactic

open OMA.S_mo_90923

namespace OMA.S_mo_90923.Scratch

variable {G : Type*} [Group G] {m : ℕ}

def cycle (m : ℕ) : Set (Multiplicative (ZMod m)) :=
  {z | z = Multiplicative.ofAdd 1 ∨ z = Multiplicative.ofAdd (-1)}

theorem walk_append {α : Type*} {S : Set α} [Group α] {n k : ℕ} {x y z : α}
    (p : Walk S n x y) (q : Walk S k y z) : Walk S (n + k) x z := by
  induction q generalizing n x with
  | nil y => simpa using p
  | @step k y z q s hs ih =>
      simpa only [Nat.add_succ] using Walk.step (ih p) hs

theorem lift_base {G : Type*} [Group G] {S : Set G} {m n : ℕ}
    {a b : G} (p : Walk S n a b) (z : Multiplicative (ZMod m)) :
    Walk (axes S m) n (a, z) (b, z) := by
  induction p with
  | nil a => exact Walk.nil _
  | @step n a b p s hs ih =>
      have hgen : (s, (1 : Multiplicative (ZMod m))) ∈ axes S m := by
        simp [axes, hs]
      simpa using Walk.step ih hgen

theorem lift_cycle {G : Type*} [Group G] {S : Set G} {m n : ℕ}
    {a : G} {z w : Multiplicative (ZMod m)} (p : Walk (cycle m) n z w) :
    Walk (axes S m) n (a, z) (a, w) := by
  induction p with
  | nil z => exact Walk.nil _
  | @step n z w p s hs ih =>
      have hgen : ((1 : G), s) ∈ axes S m := by
        change (1 : G) ∈ S ∧ s = 1 ∨
          (1 : G) = 1 ∧ (s = Multiplicative.ofAdd 1 ∨ s = Multiplicative.ofAdd (-1))
        change s = Multiplicative.ofAdd 1 ∨ s = Multiplicative.ofAdd (-1) at hs
        exact Or.inr ⟨rfl, hs⟩
      simpa using Walk.step ih hgen

theorem merge_walks {G : Type*} [Group G] {S : Set G} {m a b : ℕ}
    {x y : G} {z w : Multiplicative (ZMod m)}
    (p : Walk S a x y) (q : Walk (cycle m) b z w) :
    Walk (axes S m) (a + b) (x, z) (y, w) := by
  exact walk_append (lift_base p z) (lift_cycle (G := G) (S := S) (a := y) q)

theorem split_walk {G : Type*} [Group G] {S : Set G} {m n : ℕ}
    {u v : G × Multiplicative (ZMod m)}
    (p : Walk (axes S m) n u v) :
    ∃ a b, a + b = n ∧ Walk S a u.1 v.1 ∧ Walk (cycle m) b u.2 v.2 := by
  induction p with
  | nil q => exact ⟨0, 0, by simp, Walk.nil _, Walk.nil _⟩
  | @step n q q' p s hs ih =>
      obtain ⟨a, b, hab, hp, hq⟩ := ih
      rcases q with ⟨x, z⟩
      rcases q' with ⟨y, w⟩
      rcases s with ⟨s₁, s₂⟩
      change (s₁ ∈ S ∧ s₂ = 1) ∨ (s₁ = 1 ∧ (s₂ = Multiplicative.ofAdd 1 ∨ s₂ = Multiplicative.ofAdd (-1))) at hs
      rcases hs with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩
      · refine ⟨a + 1, b, by omega, Walk.step hp hs₁, ?_⟩
        simpa [hs₂] using hq
      · refine ⟨a, b + 1, by omega, ?_, Walk.step hq hs₂⟩
        simpa [hs₁] using hp

theorem cycle_walk_pos {m : ℕ} (x : Multiplicative (ZMod m)) :
    ∀ n, Walk (cycle m) n x (x * Multiplicative.ofAdd (n : ZMod m)) := by
  intro n
  induction n with
  | zero => simpa using (Walk.nil x)
  | succ n ih =>
      have hs : Multiplicative.ofAdd (1 : ZMod m) ∈ cycle m := Or.inl rfl
      convert Walk.step ih hs using 1
      · simp only [Nat.cast_succ, ofAdd_add, mul_assoc]

theorem cycle_walk_neg {m : ℕ} (x : Multiplicative (ZMod m)) :
    ∀ n, Walk (cycle m) n x (x * Multiplicative.ofAdd (-(n : ZMod m))) := by
  intro n
  induction n with
  | zero => simpa using (Walk.nil x)
  | succ n ih =>
      have hs : Multiplicative.ofAdd (-1 : ZMod m) ∈ cycle m := Or.inr rfl
      convert Walk.step ih hs using 1
      · simp [Nat.cast_succ, neg_add_rev, ofAdd_add, mul_assoc, mul_comm, mul_left_comm]

theorem ofAdd_nat_succ (n : ℕ) :
    Multiplicative.ofAdd ((n + 1 : ℕ) : ZMod m) =
      Multiplicative.ofAdd (n : ZMod m) * Multiplicative.ofAdd 1 := by
  rw [Nat.cast_succ, ← ofAdd_add]

theorem ofAdd_neg_nat_succ (n : ℕ) :
    Multiplicative.ofAdd (-((n + 1 : ℕ) : ZMod m)) =
      Multiplicative.ofAdd (-(n : ZMod m)) * Multiplicative.ofAdd (-1) := by
  simp [Nat.cast_succ, neg_add_rev, ofAdd_add, mul_assoc, mul_comm, mul_left_comm]

theorem cycle_endpoint_min {n : ℕ} {x y : Multiplicative (ZMod m)}
    (p : Walk (cycle m) n x y)
    (hmin : ∀ k < n, ¬ Walk (cycle m) k x y) :
    y = x * Multiplicative.ofAdd (n : ZMod m) ∨
      y = x * Multiplicative.ofAdd (-(n : ZMod m)) := by
  induction n generalizing x y with
  | zero =>
      cases p with
      | nil _ => left; simp
  | succ n ih =>
      cases p with
      | @step _ x y₀ p s hs =>
          have hminPrev : ∀ k < n, ¬ Walk (cycle m) k x y₀ := by
            intro k hk h
            exact hmin (k + 1) (by omega) (Walk.step h hs)
          have hprev := ih p hminPrev
          change s = Multiplicative.ofAdd 1 ∨ s = Multiplicative.ofAdd (-1) at hs
          rcases hs with hs | hs
          · rcases hprev with hpos | hneg
            · left
              rw [hs, hpos]
              simpa [mul_assoc] using congrArg (fun z => x * z)
                (ofAdd_nat_succ (m := m) n).symm
            · by_cases hn : n = 0
              · left
                subst n
                simpa [hs, hneg]
              · have hn0 : 1 ≤ n := by omega
                have hcast : ((n - 1 : ℕ) : ZMod m) + 1 = (n : ZMod m) := by
                  simpa using congrArg (fun k : ℕ => (k : ZMod m)) (Nat.sub_add_cancel hn0)
                have hlast :
                    (x * Multiplicative.ofAdd (-(n : ZMod m))) * Multiplicative.ofAdd 1 =
                      x * Multiplicative.ofAdd (-((n - 1 : ℕ) : ZMod m)) := by
                  calc
                    _ = x * (Multiplicative.ofAdd (-(n : ZMod m)) * Multiplicative.ofAdd 1) := by
                      simp [mul_assoc]
                    _ = x * Multiplicative.ofAdd (-(n : ZMod m) + 1) := by rw [← ofAdd_add]
                    _ = x * Multiplicative.ofAdd (-((n - 1 : ℕ) : ZMod m)) := by
                      congr 2
                      rw [← hcast]
                      ring
                have hshort : Walk (cycle m) (n - 1) x
                    (x * Multiplicative.ofAdd (-((n - 1 : ℕ) : ZMod m))) :=
                  cycle_walk_neg (m := m) x (n - 1)
                have hshort' : Walk (cycle m) (n - 1) x (y₀ * s) := by
                  rw [hneg, hs, hlast]
                  exact hshort
                exact (hmin (n - 1) (by omega) hshort').elim
          · rcases hprev with hneg | hpos
            · by_cases hn : n = 0
              · right
                subst n
                simpa [hs, hneg]
              · have hn0 : 1 ≤ n := by omega
                have hcast : ((n - 1 : ℕ) : ZMod m) + 1 = (n : ZMod m) := by
                  simpa using congrArg (fun k : ℕ => (k : ZMod m)) (Nat.sub_add_cancel hn0)
                have hlast :
                    (x * Multiplicative.ofAdd (n : ZMod m)) * Multiplicative.ofAdd (-1) =
                      x * Multiplicative.ofAdd (((n - 1 : ℕ) : ZMod m)) := by
                  calc
                    _ = x * (Multiplicative.ofAdd (n : ZMod m) * Multiplicative.ofAdd (-1)) := by
                      simp [mul_assoc]
                    _ = x * Multiplicative.ofAdd ((n : ZMod m) + (-1)) := by rw [← ofAdd_add]
                    _ = x * Multiplicative.ofAdd (((n - 1 : ℕ) : ZMod m)) := by
                      congr 2
                      rw [← hcast]
                      ring
                have hshort : Walk (cycle m) (n - 1) x
                    (x * Multiplicative.ofAdd (((n - 1 : ℕ) : ZMod m))) :=
                  cycle_walk_pos (m := m) x (n - 1)
                have hshort' : Walk (cycle m) (n - 1) x (y₀ * s) := by
                  rw [hneg, hs, hlast]
                  exact hshort
                exact (hmin (n - 1) (by omega) hshort').elim
            · right
              rw [hs, hpos]
              simpa [mul_assoc] using congrArg (fun z => x * z)
                (ofAdd_neg_nat_succ (m := m) n).symm

theorem solve :
    ∀ {G : Type*} [Group G] [Fintype G] (S : Set G)
      (_symm : ∀ s ∈ S, s⁻¹ ∈ S) (_gen : ∀ x y, ∃ n, Walk S n x y)
      (m : ℕ) [NeZero m] (x : G × Multiplicative (ZMod m)) (r : ℕ),
      Nat.card (Sphere (axes S m) x r) ≤ 2 * Fintype.card G := by
  intro G instG instFin S _symm _gen m instNe x r
  classical
  letI : Fintype G := instFin
  letI : NeZero m := instNe
  letI : Fintype (ZMod m) := inferInstance
  letI : Fintype (G × Multiplicative (ZMod m)) := inferInstance
  let T := Sphere (axes S m) x r
  have hsplit (y : T) := split_walk (S := S) (m := m) y.property.1
  choose a b hab hbase hcycle using hsplit
  have hbaseMin (y : T) {k : ℕ} (hk : k < a y) (p : Walk S k x.1 y.1.1) : False := by
    have hprod := merge_walks (S := S) p (hcycle y)
    have hr := hab y
    exact y.property.2 (k + b y) (by omega) hprod
  have hcycleMin (y : T) {k : ℕ} (hk : k < b y)
      (p : Walk (cycle m) k x.2 y.1.2) : False := by
    have hprod := merge_walks (S := S) (hbase y) p
    have hr := hab y
    exact y.property.2 (a y + k) (by omega) hprod
  have hend (y : T) :
      y.1.2 = x.2 * Multiplicative.ofAdd (b y : ZMod m) ∨
      y.1.2 = x.2 * Multiplicative.ofAdd (-(b y : ZMod m)) := by
    apply cycle_endpoint_min (hcycle y)
    intro k hk p
    exact hcycleMin y hk p
  let f : T → G × Fin 2 := fun y =>
    (y.1.1, if y.1.2 = x.2 * Multiplicative.ofAdd (b y : ZMod m) then 0 else 1)
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    dsimp [f] at h
    have hG : y₁.1.1 = y₂.1.1 := congrArg (fun z : G × Fin 2 => z.1) h
    have hbit := congrArg (fun z : G × Fin 2 => z.2) h
    have ha : a y₁ = a y₂ := by
      apply Nat.le_antisymm
      · by_contra hlt
        have hk : a y₂ < a y₁ := by omega
        exact hbaseMin y₁ hk (by simpa [hG] using hbase y₂)
      · by_contra hlt
        have hk : a y₁ < a y₂ := by omega
        exact hbaseMin y₂ hk (by simpa [hG] using hbase y₁)
    have hb : b y₁ = b y₂ := by
      have hr₁ := hab y₁
      have hr₂ := hab y₂
      rw [← ha] at hr₂
      omega
    have hy : y₁.1.2 = y₂.1.2 := by
      by_cases hp₁ : y₁.1.2 = x.2 * Multiplicative.ofAdd (b y₁ : ZMod m)
      · have hp₂ : y₂.1.2 = x.2 * Multiplicative.ofAdd (b y₂ : ZMod m) := by
          by_contra hn
          have hneq : (0 : Fin 2) = 1 := by simpa [f, hp₁, hn] using hbit
          exact (by decide : (0 : Fin 2) ≠ 1) hneq
        calc
          y₁.1.2 = x.2 * Multiplicative.ofAdd (b y₁ : ZMod m) := hp₁
          _ = x.2 * Multiplicative.ofAdd (b y₂ : ZMod m) := by rw [hb]
          _ = y₂.1.2 := hp₂.symm
      · have hm₁ := (hend y₁).resolve_left hp₁
        have hp₂ : ¬ y₂.1.2 = x.2 * Multiplicative.ofAdd (b y₂ : ZMod m) := by
          intro hp₂
          have hneq : (1 : Fin 2) = 0 := by simpa [f, hp₁, hp₂] using hbit
          exact (by decide : (1 : Fin 2) ≠ 0) hneq
        have hm₂ := (hend y₂).resolve_left hp₂
        calc
          y₁.1.2 = x.2 * Multiplicative.ofAdd (-(b y₁ : ZMod m)) := hm₁
          _ = x.2 * Multiplicative.ofAdd (-(b y₂ : ZMod m)) := by rw [hb]
          _ = y₂.1.2 := hm₂.symm
    apply Subtype.ext
    apply Prod.ext
    · exact hG
    · exact hy
  letI : Finite T := Finite.of_injective f hf
  letI : Fintype T := Fintype.ofFinite T
  have hcard : Fintype.card T ≤ Fintype.card (G × Fin 2) :=
    Fintype.card_le_of_injective f hf
  calc
    Nat.card (Sphere (axes S m) x r) = Fintype.card T := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (G × Fin 2) := hcard
    _ = 2 * Fintype.card G := by simp [Nat.mul_comm]

end OMA.S_mo_90923.Scratch

theorem OMA.solution : type_of% @OMA.S_mo_90923.main := by
  exact OMA.S_mo_90923.Scratch.solve
