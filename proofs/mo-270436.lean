import OMAStatements.S_mo_270436

-- Problem: For which groups is (non-)left orderability decidable?
-- Upstream: formal-conjectures statements/mo-270436.lean:0 (declaration OMA.S_mo_270436.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_270436

theorem OMA.solution : type_of% @OMA.S_mo_270436.main := by
  intro G _ _ w hw
  classical
  have hrej : ∀ n, rejects w n = true ↔ ¬ ∃ r, Good w n r := by
    intro n
    simp [rejects]
  constructor
  · intro hnLO
    by_contra hno
    have hex : ∀ n : ℕ, ∃ r : Fin n → Fin n → Bool, Good w n r := by
      intro n
      by_contra hnone
      exact hno ⟨n, (hrej n).mpr hnone⟩
    let X := ℕ → ℕ → Bool
    let F : ℕ → Set X := fun n => {R | Good w n (fun i j => R i.val j.val)}
    have hclosed : ∀ n, IsClosed (F n) := by
      intro n
      let π : X → (Fin n → Fin n → Bool) := fun R i j => R i.val j.val
      have hπ : Continuous π :=
        continuous_pi fun i => continuous_pi fun j =>
          (continuous_apply j.val).comp (continuous_apply i.val)
      exact (isClosed_discrete (s := {r : Fin n → Fin n → Bool | Good w n r})).preimage hπ
    have hcomp : ∀ n, IsCompact (F n) := fun n => (hclosed n).isCompact
    have hne : ∀ n, (F n).Nonempty := by
      intro n
      obtain ⟨r, hr⟩ := hex n
      refine ⟨fun a b => if ha : a < n then if hb : b < n then r ⟨a, ha⟩ ⟨b, hb⟩ else false else false, ?_⟩
      change Good w n (fun i j =>
        if ha : i.val < n then if hb : j.val < n then r ⟨i.val, ha⟩ ⟨j.val, hb⟩ else false else false)
      convert hr using 1
      ext i j
      simp [i.isLt, j.isLt]
    have hanti : ∀ {m n : ℕ}, m ≤ n → F n ⊆ F m := by
      intro m n hmn R hR
      let c : Fin m → Fin n := Fin.castLE hmn
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j
        exact hR.1 (c i) (c j)
      · intro i j
        exact hR.2.1 (c i) (c j)
      · intro i j k
        exact hR.2.2.1 (c i) (c j) (c k)
      · intro i j k l
        exact hR.2.2.2 (c i) (c j) (c k) (c l)
    have hdir : Directed (· ⊇ ·) F :=
      fun m n => ⟨max m n, hanti (le_max_left m n), hanti (le_max_right m n)⟩
    obtain ⟨R, hR_mem⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hdir hne hcomp hclosed
    have hR : ∀ n, Good w n (fun i j => R i.val j.val) := fun n => Set.mem_iInter.mp hR_mem n
    let idx : G → ℕ := fun g => (hw g).choose
    have hidx : ∀ g : G, w (idx g) = g := fun g => (hw g).choose_spec
    let leG : G → G → Prop := fun a b => R (idx a) (idx b) = true
    have hR_inv : ∀ i j k l : ℕ, (w i)⁻¹ * w j = (w k)⁻¹ * w l → R i j = R k l := by
      intro i j k l heq
      let N := max (max i j) (max k l) + 1
      have hi : i < N := by omega
      have hj : j < N := by omega
      have hk : k < N := by omega
      have hl : l < N := by omega
      exact (hR N).2.2.2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ heq
    have hle_refl : ∀ a : G, leG a a := by
      intro a
      let N := idx a + 1
      have ha : idx a < N := by omega
      exact ((hR N).1 ⟨idx a, ha⟩ ⟨idx a, ha⟩).mpr rfl |>.1
    have hle_antisymm : ∀ a b : G, leG a b → leG b a → a = b := by
      intro a b hab hba
      let N := max (idx a) (idx b) + 1
      have ha : idx a < N := by omega
      have hb : idx b < N := by omega
      have hw_eq := ((hR N).1 ⟨idx a, ha⟩ ⟨idx b, hb⟩).mp ⟨hab, hba⟩
      simpa only [hidx] using hw_eq
    have hle_trans : ∀ a b c : G, leG a b → leG b c → leG a c := by
      intro a b c hab hbc
      let N := max (idx a) (max (idx b) (idx c)) + 1
      have ha : idx a < N := by omega
      have hb : idx b < N := by omega
      have hc : idx c < N := by omega
      exact (hR N).2.2.1 ⟨idx a, ha⟩ ⟨idx b, hb⟩ ⟨idx c, hc⟩ hab hbc
    have hle_total : ∀ a b : G, leG a b ∨ leG b a := by
      intro a b
      let N := max (idx a) (idx b) + 1
      have ha : idx a < N := by omega
      have hb : idx b < N := by omega
      exact (hR N).2.1 ⟨idx a, ha⟩ ⟨idx b, hb⟩
    let pO : PartialOrder G :=
      { le := leG
        le_refl := hle_refl
        le_trans := hle_trans
        le_antisymm := hle_antisymm }
    let o : LinearOrder G :=
      { toPartialOrder := pO
        le_total := hle_total
        toDecidableLE := Classical.decRel leG }
    apply hnLO
    refine ⟨o, ?_⟩
    intro a b c hbc
    have heq : (w (idx b))⁻¹ * w (idx c) = (w (idx (a * b)))⁻¹ * w (idx (a * c)) := by
      rw [hidx, hidx, hidx, hidx]
      group
    have hReq := hR_inv (idx b) (idx c) (idx (a * b)) (idx (a * c)) heq
    change R (idx (a * b)) (idx (a * c)) = true
    rw [← hReq]
    exact hbc
  · rintro ⟨n, hn⟩ ⟨o, ho⟩
    have hnone := (hrej n).mp hn
    apply hnone
    let r : Fin n → Fin n → Bool := fun i j => @decide (o.le (w i) (w j)) (o.toDecidableLE _ _)
    have hr_iff : ∀ i j : Fin n, r i j = true ↔ o.le (w i) (w j) := by
      intro i j
      exact decide_eq_true_iff
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · intro i j
      rw [hr_iff, hr_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact o.le_antisymm _ _ h1 h2
      · intro heq
        rw [heq]
        exact ⟨o.le_refl _, o.le_refl _⟩
    · intro i j
      rw [hr_iff, hr_iff]
      exact o.le_total _ _
    · intro i j k hij hjk
      rw [hr_iff] at hij hjk ⊢
      exact o.le_trans _ _ _ hij hjk
    · intro i j k l heq
      have hiff : o.le (w i) (w j) ↔ o.le (w k) (w l) := by
        constructor
        · intro h
          have hm := ho (w k * (w i)⁻¹) (w i) (w j) h
          have h1 : w k * (w i)⁻¹ * w i = w k := by group
          have h2 : w k * (w i)⁻¹ * w j = w l := by
            calc
              w k * (w i)⁻¹ * w j = w k * ((w i)⁻¹ * w j) := by group
              _ = w k * ((w k)⁻¹ * w l) := by rw [heq]
              _ = w l := by group
          rwa [h1, h2] at hm
        · intro h
          have hm := ho (w i * (w k)⁻¹) (w k) (w l) h
          have h1 : w i * (w k)⁻¹ * w k = w i := by group
          have h2 : w i * (w k)⁻¹ * w l = w j := by
            calc
              w i * (w k)⁻¹ * w l = w i * ((w k)⁻¹ * w l) := by group
              _ = w i * ((w i)⁻¹ * w j) := by rw [← heq]
              _ = w j := by group
          rwa [h1, h2] at hm
      exact Bool.eq_iff_iff.mpr ((hr_iff i j).trans (hiff.trans (hr_iff k l).symm))
