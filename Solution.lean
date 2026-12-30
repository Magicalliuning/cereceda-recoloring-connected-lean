module

public import CerecedaRecoloringConnected

@[expose] public section

open SimpleGraph

namespace CerecedaConjecture

theorem cereceda_conjecture.variants.connected :
    ∀ (d n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ∃ m, ReachableIn G α β m :=
  CerecedaRecoloringConnected.connected_proof

end CerecedaConjecture
