import ProductBr.Curve
import ProductBr.Dictionary

noncomputable section
open Finset Polynomial
namespace ProductBr.Family

/-- All graphs and typings are deterministic parameters to the sampling law. -/
structure Layout (G : Family) where
  V : Type
  E : Type
  [finiteV : Fintype V]
  [decV : DecidableEq V]
  [finiteE : Fintype E]
  [decE : DecidableEq E]
  graph : Pairing V E
  type : V → G.J

attribute [instance] Layout.finiteV Layout.decV Layout.finiteE Layout.decE

variable {G : Family} {i : ℕ} (X : G.Extension i)

/-- Classical data on the parameter sets, indexed by types, before
a graph is chosen. The natural numbers B represent the full orders. -/
structure Arithmetic where
  A : Type
  [ringA : CommRing A]
  σ : A →+* ℂ
  faithful : Function.Injective σ
  roots : ∀ j, X.Param j → Fin (G.g j) → A
  weil : ∀ j t, Surface.Weil σ (G.Q i) (roots j t)
  fstar : ∀ j, X.Param j → ℤ[X]
  split : ∀ j t, Surface.Lists (roots j t) (fstar j t)
  B : ∀ j k, X.Param j → X.Param k → ℕ
  positive : ∀ j k t u, 0 < B j k t u
  artinTate : ∀ j k t u, Surface.ArtinTate (weil j t) (weil k u) (B j k t u)
  site : ∀ r, goodPrime r (G.Q i) → Site roots (G.Q i) r

attribute [instance] Arithmetic.ringA

namespace Arithmetic

variable {X} (D : Arithmetic X) (H : Layout G)

def repeatSite (r : ℕ) (hr : goodPrime r (G.Q i)) :
    Site (Ω:=fun v => X.Param (H.type v)) (g:=fun v => G.g (H.type v))
      (fun v => D.roots (H.type v)) (G.Q i) r where
  K := (D.site r hr).K
  size := (D.site r hr).size
  L := (D.site r hr).L
  emb := (D.site r hr).emb
  red := (D.site r hr).red
  W v := (D.site r hr).W (H.type v)
  form v := (D.site r hr).form (H.type v)
  dim v := (D.site r hr).dim (H.type v)
  matrix v := (D.site r hr).matrix (H.type v)
  reduction v := (D.site r hr).reduction (H.type v)

end Arithmetic

end ProductBr.Family
