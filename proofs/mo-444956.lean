import OMAStatements.S_mo_444956

open OMA.S_mo_444956

private lemma nf {G : Type*} [Group G] (F : MarkedMap G) (i j : Bool) (n : ℤ) :
    F.mon i j n = (if i then (F.mon false true 0)⁻¹ else 1) * F.mon false false 1 ^ n *
      (if j then F.mon false true 0 else 1) := by
  set b := F.mon false true 0
  have h1 : ∀ n : ℤ, F.mon false false n = F.mon false false 1 ^ n := by
    intro n
    let f : Multiplicative ℤ →* G :=
      { toFun := fun x => F.mon false false x.toAdd
        map_one' := F.id_mon false
        map_mul' := fun x y => F.comp_mon false false false x.toAdd y.toAdd }
    simpa [f] using f.map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  have h2 : ∀ j, F.mon false j 0 = if j then b else 1 := fun j => by
    cases j <;> simp [b, F.id_mon]
  have h3 : ∀ i, F.mon i false 0 = (if i then b else 1)⁻¹ := fun i => by
    have h := F.comp_mon i false i 0 0
    rw [add_zero, F.id_mon i, h2 i] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have A := F.comp_mon i false j 0 n
  have B := F.comp_mon false false j n 0
  rw [zero_add] at A
  rw [add_zero] at B
  rw [A, B, h3 i, h1 n, h2 j]
  cases i <;> simp [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_444956.main := by
  intro G _ _
  constructor
  · constructor
    · intro F H e
      have ha := congrArg Prod.fst e
      have hb := congrArg Prod.snd e
      simp only at ha hb
      have hm : F.mon = H.mon := by
        funext i j n
        rw [nf F, nf H, ha, hb]
      cases F; cases H; congr
    · rintro ⟨a, b⟩
      refine ⟨{ mon := fun i j n => (if i then b⁻¹ else 1) * a ^ n * (if j then b else 1)
                id_mon := by simp
                comp_mon := by intro i j k m n; cases j <;> simp [zpow_add, mul_assoc] }, ?_⟩
      simp
  · intro F
    simpa using nf F true true 1
