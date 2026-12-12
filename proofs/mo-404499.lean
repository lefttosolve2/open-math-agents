import OMAStatements.S_mo_404499
import Mathlib

open OMA.S_mo_404499

namespace OMA.P_mo_404499

abbrev carrierGroup (G : GroupData) : Group G.Carrier :=
  letI : Mul G.Carrier := ⟨G.mul⟩
  letI : One G.Carrier := ⟨G.one⟩
  letI : Inv G.Carrier := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

theorem power (G : GroupData) (x : G.Carrier) (n : Nat) :
    gPow G x n = @HPow.hPow _ _ _ (letI := carrierGroup G; inferInstance) x n := by
  letI := carrierGroup G
  change gPow G x n = x ^ n
  induction n with
  | zero => rfl
  | succ n ih =>
    change G.mul (gPow G x n) x = x ^ (n + 1)
    rw [ih, pow_succ]
    rfl

lemma square_intertwines {H : Type} [Group H] {d x y : H}
    (h : d * x = y * d) (h' : d * y = x * d) : (d * d) * x = x * (d * d) := by
  rw [mul_assoc, h, ← mul_assoc, h', mul_assoc]

lemma words3 {H : Type} [Group H] (x y : H) (h12 : x * y * x = y * x * y) :
    let d := x * y * x
    (x * y)^3 = d * d ∧ d * x = y * d ∧ d * y = x * d := by
  dsimp only
  simp only [pow_succ, pow_zero, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_assoc] using congrArg (fun t => x * y * x * t) h12.symm
  · simpa only [mul_assoc] using congrArg (fun t => t * x) h12
  · simpa only [mul_assoc] using congrArg (fun t => x * t) h12.symm


lemma words4 {H : Type} [Group H] (x y z : H)
    (h12 : x * y * x = y * x * y) (h23 : y * z * y = z * y * z)
    (h13 : x * z = z * x) :
    let a := x * y * z
    let b := a * x
    let d := a * x * y * x
    d * x = z * d ∧ d * y = y * d ∧ d * z = x * d ∧
    a^4 = d * d ∧ b^3 = d * d ∧ a^2 * (b * a * b) = (b * a * b) * a^2 ∧
    a * x = y * a ∧ a * y = z * a := by
  dsimp only
  simp only [pow_succ, pow_zero, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mul_assoc]
    calc
      x * (y * (z * (x * (y * (x * (x)))))) = x * (y * (z * (y * (x * (y * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * t * x) h12
      _ = x * (z * (y * (z * (x * (y * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => x * t * x * y * x) h23
      _ = z * (x * (y * (z * (x * (y * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => t * y * z * x * y * x) h13
  · simp only [mul_assoc]
    calc
      x * (y * (z * (x * (y * (x * (y)))))) = x * (y * (z * (x * (x * (y * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * t) h12.symm
      _ = x * (y * (x * (z * (x * (y * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * t * x * y * x) h13.symm
      _ = y * (x * (y * (z * (x * (y * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => t * z * x * y * x) h12
  · simp only [mul_assoc]
    calc
      x * (y * (z * (x * (y * (x * (z)))))) = x * (y * (z * (x * (y * (z * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * t) h13
      _ = x * (y * (x * (z * (y * (z * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * t * y * z * x) h13.symm
      _ = x * (y * (x * (y * (z * (y * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * x * t * x) h23.symm
      _ = x * (x * (y * (x * (z * (y * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => x * t * z * y * x) h12.symm
      _ = x * (x * (y * (z * (x * (y * (x)))))) := by simpa only [mul_assoc] using congrArg (fun t => x * x * y * t * y * x) h13
  · simp only [mul_assoc]
    calc
      x * (y * (z * (x * (y * (z * (x * (y * (z * (x * (y * (z))))))))))) = x * (y * (z * (x * (y * (x * (z * (y * (z * (x * (y * (z))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * t * y * z * x * y * z) h13.symm
      _ = x * (y * (z * (x * (y * (x * (y * (z * (y * (x * (y * (z))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * t * x * y * z) h23.symm
      _ = x * (y * (z * (x * (y * (x * (y * (z * (x * (y * (x * (z))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * y * z * t * z) h12.symm
      _ = x * (y * (z * (x * (y * (x * (y * (z * (x * (y * (z * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * y * z * x * y * t) h13
      _ = x * (y * (z * (x * (y * (x * (y * (x * (z * (y * (z * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * y * t * y * z * x) h13.symm
      _ = x * (y * (z * (x * (y * (x * (y * (x * (y * (z * (y * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * y * x * t * x) h23.symm
      _ = x * (y * (z * (x * (y * (x * (x * (y * (x * (z * (y * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * t * z * y * x) h12.symm
      _ = x * (y * (z * (x * (y * (x * (x * (y * (z * (x * (y * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * x * y * t * y * x) h13
  · simp only [mul_assoc]
    calc
      x * (y * (z * (x * (x * (y * (z * (x * (x * (y * (z * (x))))))))))) = x * (y * (z * (x * (x * (y * (x * (z * (x * (y * (z * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * x * y * t * x * y * z * x) h13.symm
      _ = x * (y * (z * (x * (y * (x * (y * (z * (x * (y * (z * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * t * z * x * y * z * x) h12
      _ = x * (y * (z * (x * (y * (x * (y * (x * (z * (y * (z * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * y * t * y * z * x) h13.symm
      _ = x * (y * (z * (x * (y * (x * (y * (x * (y * (z * (y * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * y * x * t * x) h23.symm
      _ = x * (y * (z * (x * (y * (x * (x * (y * (x * (z * (y * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * t * z * y * x) h12.symm
      _ = x * (y * (z * (x * (y * (x * (x * (y * (z * (x * (y * (x))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * x * y * t * y * x) h13
  · simp only [mul_assoc]
    calc
      x * (y * (z * (x * (y * (z * (x * (y * (z * (x * (x * (y * (z * (x * (y * (z * (x)))))))))))))))) = x * (y * (z * (x * (y * (x * (z * (y * (z * (x * (x * (y * (z * (x * (y * (z * (x)))))))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * t * y * z * x * x * y * z * x * y * z * x) h13.symm
      _ = x * (y * (z * (x * (y * (x * (y * (z * (y * (x * (x * (y * (z * (x * (y * (z * (x)))))))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * y * x * t * x * x * y * z * x * y * z * x) h23.symm
      _ = x * (y * (z * (x * (x * (y * (x * (z * (y * (x * (x * (y * (z * (x * (y * (z * (x)))))))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * t * z * y * x * x * y * z * x * y * z * x) h12.symm
      _ = x * (y * (z * (x * (x * (y * (z * (x * (y * (x * (x * (y * (z * (x * (y * (z * (x)))))))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * x * y * t * y * x * x * y * z * x * y * z * x) h13
      _ = x * (y * (z * (x * (x * (y * (z * (x * (y * (x * (x * (y * (z * (x * (y * (x * (z)))))))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * x * y * z * x * y * x * x * y * z * x * y * t) h13.symm
      _ = x * (y * (z * (x * (x * (y * (z * (x * (y * (x * (x * (y * (z * (y * (x * (y * (z)))))))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * x * y * z * x * y * x * x * y * z * t * z) h12
      _ = x * (y * (z * (x * (x * (y * (z * (x * (y * (x * (x * (z * (y * (z * (x * (y * (z)))))))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * x * y * z * x * y * x * x * t * x * y * z) h23
      _ = x * (y * (z * (x * (x * (y * (z * (x * (y * (x * (z * (x * (y * (z * (x * (y * (z)))))))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * x * y * z * x * y * x * t * y * z * x * y * z) h13
      _ = x * (y * (z * (x * (x * (y * (z * (x * (y * (z * (x * (x * (y * (z * (x * (y * (z)))))))))))))))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * z * x * x * y * z * x * y * t * x * y * z * x * y * z) h13
  · simp only [mul_assoc]
    calc
      x * (y * (z * (x))) = x * (y * (x * (z))) := by simpa only [mul_assoc] using congrArg (fun t => x * y * t) h13.symm
      _ = y * (x * (y * (z))) := by simpa only [mul_assoc] using congrArg (fun t => t * z) h12
  · simp only [mul_assoc]
    calc
      x * (y * (z * (y))) = x * (z * (y * (z))) := by simpa only [mul_assoc] using congrArg (fun t => x * t) h23
      _ = z * (x * (y * (z))) := by simpa only [mul_assoc] using congrArg (fun t => t * y * z) h13

lemma reverse4 {H : Type} [Group H] (a b : H) (ha : a^4 = 1) (hb : b^3 = 1)
    (hc : a^2 * (b * a * b) = (b * a * b) * a^2) :
    let x := a⁻¹ * b
    let y := a * x * a⁻¹
    let z := a * y * a⁻¹
    x * y * z = a ∧ x * y * x = y * x * y ∧ y * z * y = z * y * z ∧ x * z = z * x := by
  let x := a⁻¹ * b
  let y := a * x * a⁻¹
  let z := a * y * a⁻¹
  have hi : a⁻¹ * a⁻¹ = a * a := by
    apply mul_right_cancel (b := a * a)
    calc
      a⁻¹ * a⁻¹ * (a * a) = 1 := by group
      _ = _ := by simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using ha.symm
  have hxyz : x * y * z = a := calc
    _ = a⁻¹ * (b * b * b) * (a⁻¹ * a⁻¹) := by dsimp [x, y, z]; group
    _ = a := by rw [← show b^3 = b * b * b by simp [pow_succ], hb, mul_one, hi]; group
  have hxz : x * z = z * x := calc
    _ = a⁻¹ * ((b * a * b) * (a⁻¹ * a⁻¹)) := by dsimp [x, y, z]; group
    _ = a⁻¹ * ((a * a) * (b * a * b)) := by rw [hi, ← show (a * a) * (b * a * b) = (b * a * b) * (a * a) by simpa only [pow_two] using hc]
    _ = a * (b * a * b) := by group
    _ = a * b * ((a⁻¹ * a⁻¹) * a⁻¹) * b := by rw [hi]; group
    _ = z * x := by dsimp [x, y, z]; group
  have hxy : a * x = y * a := by dsimp [y]; group
  have h12 : x * y * x = y * x * y := by
    apply mul_right_cancel (b := z)
    simpa only [← mul_assoc, hxz.symm] using (show x * y * (z * x) = y * (x * y * z) by
      rw [← mul_assoc, hxyz, hxy])
  have h23 : y * z * y = z * y * z := calc
    _ = a * (x * y * x) * a⁻¹ := by dsimp [y, z]; group
    _ = a * (y * x * y) * a⁻¹ := by rw [h12]
    _ = z * y * z := by dsimp [y, z]; group
  exact ⟨hxyz, h12, h23, hxz⟩

def transposition (i j : Fin 4) : Perm4 :=
  let e := Equiv.swap i j
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

lemma perm_eq {p q : Perm4} (h : ∀ i, p.toFun i = q.toFun i)
    (h' : ∀ i, p.invFun i = q.invFun i) : p = q := by
  have hf := funext h
  have hg := funext h'
  cases p
  cases q
  cases hf
  cases hg
  rfl

end OMA.P_mo_404499

open OMA.P_mo_404499

theorem OMA.solution : type_of% @OMA.S_mo_404499.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n p hn hp
    have hn' : 2 ≤ n := by omega
    have he : n*p + 4 = (n-2)*(p-2) + 2*(n+p) := by
      zify [hn', hp]
      ring
    have h : n*p < 2*(n+p) ↔ (n-2)*(p-2) < 4 := by omega
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      rw [h]
      omega
    · rintro rfl
      rw [h]
      omega
    · rintro rfl
      rw [h]
      omega
    · intro hn6
      rw [h]
      constructor
      · intro ht
        by_contra hne
        have hm := Nat.mul_le_mul_left (n-2) (show 1 ≤ p-2 by omega)
        simp only [Nat.mul_one] at hm
        omega
      · rintro rfl
        simp
  · intro G
    letI := carrierGroup G
    constructor
    · intro r
      let d := r.s1 * r.s2 * r.s1
      have ⟨ht, hx, hy⟩ := words3 r.s1 r.s2 r.braid12
      simp only [b3FullTwist, power]
      change (r.s1 * r.s2)^3 = d^2 ∧
        (r.s1 * r.s2)^3 * r.s1 = r.s1 * (r.s1 * r.s2)^3 ∧
        (r.s1 * r.s2)^3 * r.s2 = r.s2 * (r.s1 * r.s2)^3
      rw [ht, pow_two]
      exact ⟨rfl, square_intertwines hx hy, square_intertwines hy hx⟩
    · let toOrb (r : B3CentralRep G) : Orb3Rep G := by
        refine ⟨r.s1 * r.s2 * r.s1, r.s1 * r.s2, ?_, r.twist_one⟩
        rw [power]
        change (r.s1 * r.s2 * r.s1)^2 = 1
        rw [pow_two, ← (words3 r.s1 r.s2 r.braid12).1]
        exact (power G _ 3).symm.trans r.twist_one
      let ofOrb (o : Orb3Rep G) : B3CentralRep G := by
        let x := o.b⁻¹ * o.a
        let y := o.a⁻¹ * o.b * o.b
        have ha : o.a^2 = 1 := (power G _ 2).symm.trans o.ha2
        have hb : o.b^3 = 1 := (power G _ 3).symm.trans o.hb3
        have hab : o.a⁻¹ = o.a := by
          apply mul_right_cancel (b := o.a)
          rw [inv_mul_cancel, ← pow_two, ha]
        have hxy : x * y = o.b := by dsimp [x, y]; group
        refine ⟨⟨x, y, ?_⟩, ?_⟩
        · change x * y * x = y * x * y
          rw [hxy, mul_assoc y, hxy]
          dsimp [x, y]
          rw [mul_inv_cancel_left]
          calc
            o.a = o.a⁻¹ * o.b^3 := by rw [hb, mul_one, hab]
            _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        · rw [power]
          change (x * y)^3 = 1
          rw [hxy, hb]
      refine ⟨toOrb, ofOrb, ?_, ?_⟩
      · intro r
        have hx : (ofOrb (toOrb r)).s1 = r.s1 := by
          change (r.s1 * r.s2)⁻¹ * (r.s1 * r.s2 * r.s1) = r.s1
          group
        have hy : (ofOrb (toOrb r)).s2 = r.s2 := by
          change (r.s1 * r.s2 * r.s1)⁻¹ * (r.s1 * r.s2) * (r.s1 * r.s2) = r.s2
          group
        generalize ofOrb (toOrb r) = s at hx hy ⊢
        cases r with
        | mk r hr =>
          cases s with
          | mk s hs => cases r; cases s; cases hx; cases hy; rfl
      · intro o
        have hxy : (ofOrb o).s1 * (ofOrb o).s2 = o.b := by
          change (o.b⁻¹ * o.a) * (o.a⁻¹ * o.b * o.b) = o.b
          group
        have ha : (toOrb (ofOrb o)).a = o.a := by
          change (ofOrb o).s1 * (ofOrb o).s2 * (o.b⁻¹ * o.a) = o.a
          rw [hxy, mul_inv_cancel_left]
        have hb : (toOrb (ofOrb o)).b = o.b := hxy
        generalize toOrb (ofOrb o) = s at ha hb ⊢
        cases o; cases s; cases ha; cases hb; rfl
  · intro G
    letI := carrierGroup G
    constructor
    · intro r
      let x := r.s1
      let y := r.s2
      let z := r.s3
      let a := x * y * z
      let b := a * x
      let d := a * x * y * x
      have ⟨hx, hy, hz, ha, hb, hc, _, _⟩ := words4 x y z r.braid12 r.braid23 r.comm13
      simp only [power]
      change d * x = z * d ∧ d * y = y * d ∧ d * z = x * d ∧
        (d * d) * x = x * (d * d) ∧ (d * d) * y = y * (d * d) ∧
        (d * d) * z = z * (d * d) ∧ a^4 = d * d ∧ b^3 = d * d ∧
        a^2 * (b * a * b) = (b * a * b) * a^2
      exact ⟨hx, hy, hz, square_intertwines hx hz, square_intertwines hy hy,
        square_intertwines hz hx, ha, hb, hc⟩
    · let toOrb (r : B4CentralRep G) : Orb4Rep G := by
        let a := r.s1 * r.s2 * r.s3
        let b := a * r.s1
        have h := (words4 r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13).2.2.2
        refine ⟨a, b, (power G _ 4).trans (h.1.trans r.twist_one),
          (power G _ 3).trans (h.2.1.trans r.twist_one), ?_⟩
        rw [power]
        change a^2 * (b * a * b) = (b * a * b) * a^2
        exact h.2.2.1
      let ofOrb (o : Orb4Rep G) : B4CentralRep G := by
        let x := o.a⁻¹ * o.b
        let y := o.a * x * o.a⁻¹
        let z := o.a * y * o.a⁻¹
        have ha : o.a^4 = 1 := (power G _ 4).symm.trans o.ha4
        have hb : o.b^3 = 1 := (power G _ 3).symm.trans o.hb3
        have hc : o.a^2 * (o.b * o.a * o.b) = (o.b * o.a * o.b) * o.a^2 := by
          have h := o.hcomm
          rw [power] at h
          change o.a^2 * (o.b * o.a * o.b) = (o.b * o.a * o.b) * o.a^2 at h
          exact h
        have h := reverse4 o.a o.b ha hb hc
        have h12 := h.2.1
        have h23 := h.2.2.1
        have h13 := h.2.2.2
        refine ⟨⟨x, y, z, h12, h23, h13⟩, ?_⟩
        let d := x * y * z * x * y * x
        change d * d = 1
        calc
          d * d = (x * y * z)^4 := (words4 x y z h12 h23 h13).2.2.2.1.symm
          _ = 1 := by rw [h.1, ha]
      refine ⟨toOrb, ofOrb, ?_, ?_⟩
      · intro r
        let a := r.s1 * r.s2 * r.s3
        have ⟨_, _, _, _, _, _, hx, hy⟩ := words4 r.s1 r.s2 r.s3 r.braid12 r.braid23 r.comm13
        have h1 : (ofOrb (toOrb r)).s1 = r.s1 := by
          change a⁻¹ * (a * r.s1) = r.s1
          group
        have h2 : (ofOrb (toOrb r)).s2 = r.s2 := by
          change a * (ofOrb (toOrb r)).s1 * a⁻¹ = r.s2
          rw [h1, show a * r.s1 = r.s2 * a from hx]
          group
        have h3 : (ofOrb (toOrb r)).s3 = r.s3 := by
          change a * (ofOrb (toOrb r)).s2 * a⁻¹ = r.s3
          rw [h2, show a * r.s2 = r.s3 * a from hy]
          group
        generalize ofOrb (toOrb r) = s at h1 h2 h3 ⊢
        cases r with
        | mk r hr =>
          cases s with
          | mk s hs => cases r; cases s; cases h1; cases h2; cases h3; rfl
      · intro o
        have ha : o.a^4 = 1 := (power G _ 4).symm.trans o.ha4
        have hb : o.b^3 = 1 := (power G _ 3).symm.trans o.hb3
        have hc : o.a^2 * (o.b * o.a * o.b) = (o.b * o.a * o.b) * o.a^2 := by
          have h := o.hcomm
          rw [power] at h
          change o.a^2 * (o.b * o.a * o.b) = (o.b * o.a * o.b) * o.a^2 at h
          exact h
        have h1 : (toOrb (ofOrb o)).a = o.a := (reverse4 o.a o.b ha hb hc).1
        have h2 : (toOrb (ofOrb o)).b = o.b := by
          change (toOrb (ofOrb o)).a * (o.a⁻¹ * o.b) = o.b
          rw [h1, mul_inv_cancel_left]
        generalize toOrb (ofOrb o) = s at h1 h2 ⊢
        cases o; cases s; cases h1; cases h2; rfl
  · let r : B4CentralRep sym4Group :=
      ⟨⟨transposition 0 1, transposition 1 2, transposition 2 3,
        by apply perm_eq <;> intro i <;> fin_cases i <;> rfl,
        by apply perm_eq <;> intro i <;> fin_cases i <;> rfl,
        by apply perm_eq <;> intro i <;> fin_cases i <;> rfl⟩,
        by apply perm_eq <;> intro i <;> fin_cases i <;> rfl⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · apply perm_eq <;> intro i <;> fin_cases i <;> rfl
    · intro h
      have hh := congrArg (fun p : Perm4 => p.toFun 0) h
      exact (by decide : (1 : Fin 4) ≠ 0) hh
    · intro h
      have hh := congrArg (fun p : Perm4 => p.toFun 0) h
      exact (by decide : (2 : Fin 4) ≠ 0) hh
