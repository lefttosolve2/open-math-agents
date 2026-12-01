import OMAStatements.S_mo_400738
open OMA.S_mo_400738
open scoped BigOperators
namespace Aux
abbrev F := ZMod 2
variable {m : ℕ}
theorem bit (a : F) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h|h
  · exact Or.inl (ZMod.val_injective 2 (show a.val = 0 from h))
  · exact Or.inr (ZMod.val_injective 2 (show a.val = 1 from h))
theorem selfF (a : F) : a + a = 0 := by rcases bit a with h|h <;> rw [h] <;> decide
theorem selfV (x : V m) : x + x = 0 := by
  apply Prod.ext <;> funext i <;> exact selfF _
theorem negF (a : F) : -a = a := by
  apply neg_eq_of_add_eq_zero_left; exact selfF a
def B (x y : V m) : F := ∑ i, (x.1 i * y.2 i + y.1 i * x.2 i)
theorem polar (x y : V m) : q m (x+y) = q m x + q m y + B x y := by
  unfold q B
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring
theorem b_eq (x y : V m) : b m x y = B x y := by rw [b, polar]; ring
theorem sym (x y : V m) : B x y = B y x := by unfold B; simp only [add_comm]
theorem alt (x : V m) : B x x = 0 := by simp [B, selfF]
theorem ba (x y z : V m) : B x (y+z) = B x y + B x z := by
  unfold B
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring
theorem bs (x y : V m) (c : F) : B x (c • y) = c * B x y := by
  unfold B
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change x.1 i * (c * y.2 i) + (c * y.1 i) * x.2 i = _
  ring
theorem qs (x : V m) (c : F) : q m (c • x) = c * q m x := by
  rcases bit c with h|h <;> simp [h, q]
theorem detect (x : V m) (h : x ≠ 0) : ∃ y, B x y = 1 := by
  classical
  by_contra! hn
  have hz : ∀ y, B x y = 0 := fun y => (bit _).resolve_right (hn y)
  apply h
  apply Prod.ext <;> funext i
  · have hh := hz ((0 : Fin m → F), fun j => if j = i then 1 else 0)
    simpa [B, Finset.sum_ite_eq', mul_ite] using hh
  · have hh := hz ((fun j => if j = i then (1 : F) else 0), (0 : Fin m → F))
    simpa [B, Finset.sum_ite_eq', ite_mul] using hh
theorem orthWitness (v w : V m) (hv : v ≠ 0) (hw : w ≠ 0) (hne : w ≠ v) :
    ∃ x, B v x = 0 ∧ B w x = 1 := by
  obtain ⟨y, hy⟩ := detect v hv
  by_contra! h
  have hz : ∀ x, B w x = B v x * B w y := by
    intro x
    rcases bit (B v x) with hx|hx
    · simpa [hx] using (bit (B w x)).resolve_right (h x hx)
    · have hh : B v (x+y) = 0 := by rw [ba, hx, hy]; decide
      have he := (bit (B w (x+y))).resolve_right (h _ hh)
      rw [ba] at he
      simpa [hx, negF] using (eq_neg_of_add_eq_zero_left he)
  have he : w = B w y • v := by
    by_contra hn
    have hn' : w + B w y • v ≠ 0 := by
      intro hh
      apply hn
      calc
        w = (w + B w y • v) + B w y • v := by rw [add_assoc, selfV, add_zero]
        _ = _ := by rw [hh, zero_add]
    obtain ⟨x, hx⟩ := detect _ hn'
    rw [sym, ba, bs, sym x w, sym x v, hz, mul_comm (B w y), selfF] at hx
    exact zero_ne_one hx
  rcases bit (B w y) with hh|hh
  · exact hw (by simpa [hh] using he)
  · exact hne (by simpa [hh] using he)

-- Orthogonal transvections connect singular vectors with pairing one.
def trans (a : V m) : V m →ₗ[F] V m where
  toFun x := x + B a x • a
  map_add' x y := by rw [ba, add_smul]; abel
  map_smul' c x := by simp only [RingHom.id_apply, bs, smul_add, mul_smul]
def transE (a : V m) : V m ≃ₗ[F] V m :=
  LinearEquiv.ofInvolutive (trans a) (by
    intro x
    change (x + B a x • a) + B a (x + B a x • a) • a = x
    rw [ba, bs, alt, mul_zero, add_zero, add_assoc, selfV, add_zero])
theorem trans_eq (a x : V m) : transE a x = x + B a x • a := rfl
theorem trans_q (a : V m) (ha : q m a = 1) (x : V m) : q m (transE a x) = q m x := by
  rw [trans_eq, polar, qs, bs, sym x a, ha]
  rcases bit (B a x) with h|h <;> simp [h, add_assoc, selfF]

-- An Eichler transformation handles the orbit with pairing one against v.
def eich (v a : V m) : V m →ₗ[F] V m where
  toFun x := x + B v x • a + (B a x + q m a * B v x) • v
  map_add' x y := by simp only [ba, mul_add, add_smul]; abel
  map_smul' c x := by
    simp only [RingHom.id_apply, bs, smul_add, ← mul_smul, mul_add]
    rw [mul_left_comm (q m a) c]
theorem eich_b (v a x : V m) (h : B v a = 0) :
    B v (eich v a x) = B v x ∧ B a (eich v a x) = B a x := by
  change B v (x + B v x • a + (B a x + q m a * B v x) • v) = _ ∧
    B a (x + B v x • a + (B a x + q m a * B v x) • v) = _
  have h' : B a v = 0 := (sym a v).trans h
  simp [ba, bs, alt, h, h']
def eichE (v a : V m) (h : B v a = 0) : V m ≃ₗ[F] V m :=
  LinearEquiv.ofInvolutive (eich v a) (by
    intro x
    change eich v a x + B v (eich v a x) • a + (B a (eich v a x) + q m a * B v (eich v a x)) • v = x
    rw [(eich_b v a x h).1, (eich_b v a x h).2]
    change x + B v x • a + (B a x + q m a * B v x) • v + B v x • a + (B a x + q m a * B v x) • v = x
    rw [add_right_comm (x + B v x • a), add_assoc x, selfV, add_zero, add_assoc, selfV, add_zero])
theorem eich_eq (v a x : V m) (h : B v a = 0) :
    eichE v a h x = x + B v x • a + (B a x + q m a * B v x) • v := rfl
theorem eich_q (v a : V m) (hv : q m v = 0) (h : B v a = 0) (x : V m) :
    q m (eichE v a h x) = q m x := by
  have hB : B (x + B v x • a) v = B v x := by
    rw [sym, ba, bs, h, mul_zero, add_zero]
  rw [eich_eq, polar, polar, qs, qs, hv, bs, bs, hB, sym x a, mul_zero, add_zero]
  rcases bit (B v x) with hx|hx
  · simp [hx]
  · simp only [hx, one_mul, mul_one]
    rw [show q m x + q m a + B a x + (B a x + q m a) =
      q m x + (q m a + q m a) + (B a x + B a x) by ring, selfF, selfF, add_zero, add_zero]

theorem step (v x y : V m) (hx : q m x = 0) (hy : q m y = 0)
    (hxy : B x y = 1) (hv : B v x = B v y) :
    ∃ g : V m ≃ₗ[F] V m, (∀ z, q m (g z) = q m z) ∧ g v = v ∧ g x = y := by
  refine ⟨transE (x+y), trans_q _ (by simp [polar, hx, hy, hxy]), ?_, ?_⟩
  · rw [trans_eq, sym (x+y) v, ba, hv, selfF, zero_smul, add_zero]
  · rw [trans_eq, sym (x+y) x, ba, alt, hxy, zero_add, one_smul, ← add_assoc, selfV, zero_add]
end Aux
open Aux

theorem OMA.solution : type_of% @OMA.S_mo_400738.main := by
  intro m v w w' hv hqv hqw hw hwv hqw' hw' hw'v
  constructor
  · rintro ⟨g, hg, hgv, hgw⟩
    have he : b m (g v) (g w) = b m v w := by simp only [b, ← map_add, hg]
    rwa [hgv, hgw, eq_comm] at he
  · simp only [b_eq]
    intro he
    rcases bit (B v w) with h|h
    · have h' := he.symm.trans h
      rcases bit (B w w') with hh|hh
      · obtain ⟨x, hxv, hxw⟩ := orthWitness v w hv hw hwv
        obtain ⟨y, hyv, hyw⟩ := orthWitness v w' hv hw' hw'v
        have hex : ∃ z, B v z = 0 ∧ B w z = 1 ∧ B w' z = 1 := by
          rcases bit (B w' x) with hxx|hxx
          · rcases bit (B w y) with hyy|hyy
            · exact ⟨x+y, by simp [ba, hxv, hyv], by simp [ba, hxw, hyy], by simp [ba, hxx, hyw]⟩
            · exact ⟨y, hyv, hyy, hyw⟩
          · exact ⟨x, hxv, hxw, hxx⟩
        -- Adding w if necessary makes the common witness singular.
        obtain ⟨z, hzv, hzw, hzw'⟩ : ∃ z, B v z = 0 ∧ B w z = 1 ∧ B w' z = 1 ∧ q m z = 0 := by
          obtain ⟨z, hzv, hzw, hzw'⟩ := hex
          rcases bit (q m z) with hq|hq
          · exact ⟨z, hzv, hzw, hzw', hq⟩
          · refine ⟨z+w, by simp [ba, hzv, h], by simp [ba, hzw, alt], ?_, ?_⟩
            · rw [ba, hzw', sym w' w, hh, add_zero]
            · rw [polar, hq, hqw, sym z w, hzw]; decide
        obtain ⟨g, hg, hgv, hgw⟩ := step v w z hqw hzw'.2 hzw (h.trans hzv.symm)
        obtain ⟨f, hf, hfv, hfz⟩ := step v z w' hzw'.2 hqw' ((sym z w').trans hzw'.1) (hzv.trans h'.symm)
        exact ⟨g.trans f, fun x => (hf (g x)).trans (hg x), by simp [hgv, hfv], by simp [hgw, hfz]⟩
      · exact step v w w' hqw hqw' hh he
    · have ha : B v (w+w') = 0 := by rw [ba, ← he, selfF]
      refine ⟨eichE v (w+w') ha, eich_q _ _ hqv ha, ?_, ?_⟩
      · rw [eich_eq, alt, sym (w+w') v, ha]; simp
      · rw [eich_eq, h, one_smul, sym (w+w') w, ba, alt, zero_add, polar, hqw, hqw', zero_add, zero_add, mul_one, selfF, zero_smul, add_zero, ← add_assoc, selfV, zero_add]
