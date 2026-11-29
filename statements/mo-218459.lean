import Mathlib

namespace OMA.S_mo_218459

theorem main :
    ∀ {Pprev Pn P Aprev An A F : Type*}
      [AddCommGroup Pprev] [AddCommGroup Pn] [AddCommGroup P]
      [AddCommGroup Aprev] [AddCommGroup An] [AddCommGroup A]
      [AddCommGroup F]
      (i : Pprev →+ P) (q : P →+ Pn)
      (δprev : Pprev →+ Aprev) (δn : Pn →+ An)
      (δ : P →+ A) (φ : A →+ F)
      (ιprev : Aprev →+ A) (ιn : An →+ A)
      (πprev : A →+ Aprev) (πn : A →+ An)
      (hi_inj : Function.Injective i)
      (hexact_iq : Function.Exact i q)
      (hq_surj : Function.Surjective q)
      (hδn_bij : Function.Bijective δn)
      (hδprev : δ.comp i = ιprev.comp δprev)
      (hδn : πn.comp δ = δn.comp q)
      (hcomplex : φ.comp δ = 0)
      (hprev : Function.Exact δprev (φ.comp ιprev))
      (hπprev_ιprev : πprev.comp ιprev = AddMonoidHom.id Aprev)
      (hπn_ιn : πn.comp ιn = AddMonoidHom.id An)
      (hιprev_πn : Function.Exact ιprev πn),
      Function.Exact δ φ := by sorry

end OMA.S_mo_218459
