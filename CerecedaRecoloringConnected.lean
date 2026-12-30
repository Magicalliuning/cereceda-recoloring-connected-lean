module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Push

@[expose] public section

namespace SimpleGraph

open scoped Classical in
/-- The neighbours of `v` lying inside `s`. -/
noncomputable def neighborsWithin {V : Type*} (H : SimpleGraph V) (s : Finset V) (v : V) :
    Finset V := s.filter (H.Adj v)

/-- `H` is `r`-degenerate when every induced subgraph has a vertex of degree at most `r`, that is,
every nonempty vertex set contains a vertex with at most `r` neighbours inside it. -/
def IsDegenerate {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (neighborsWithin H s v).card ≤ r

end SimpleGraph

open SimpleGraph

namespace CerecedaConjecture

variable {V : Type*}

/-- `α` is a proper colouring of `G`. -/
def IsProper (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) : Prop :=
  ∀ u v, G.Adj u v → α u ≠ α v

/-- The proper colourings `α` and `β` of `G` are joined by at most `m` recolouring steps: there
is a sequence of `m + 1` proper colourings from `α` to `β` in which consecutive colourings differ
at no more than one vertex. -/
def ReachableIn (G : SimpleGraph V) {ℓ : ℕ} (α β : V → Fin ℓ) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V → Fin ℓ, f 0 = α ∧ f (Fin.last m) = β ∧ (∀ i, IsProper G (f i)) ∧
    ∀ i : Fin m, ∀ u v, f i.castSucc u ≠ f i.succ u → f i.castSucc v ≠ f i.succ v → u = v

end CerecedaConjecture

namespace CerecedaRecoloringConnected

open CerecedaConjecture

private lemma reachableIn_refl {V : Type*} (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ)
    (hα : IsProper G α) : ReachableIn G α α 0 :=
  ⟨fun _ => α, rfl, rfl, fun _ => hα, fun i => i.elim0⟩

private lemma reachableIn_single {V : Type*} [DecidableEq V] (G : SimpleGraph V) {ℓ : ℕ}
    (α : V → Fin ℓ) (v : V) (c : Fin ℓ)
    (hα : IsProper G α) (hβ : IsProper G (Function.update α v c)) :
    ReachableIn G α (Function.update α v c) 1 := by
  refine ⟨fun i => if i = 0 then α else Function.update α v c, rfl, rfl, ?_, ?_⟩
  · intro i
    by_cases h0 : i = 0
    · simpa [h0] using hα
    · simpa [h0] using hβ
  · intro i u w hu hw
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, ↓reduceIte, one_ne_zero] at hu hw
    have hu_eq : u = v := by
      by_contra h
      exact hu (by simp [Function.update_of_ne h])
    have hw_eq : w = v := by
      by_contra h
      exact hw (by simp [Function.update_of_ne h])
    exact hu_eq.trans hw_eq.symm

private lemma reachableIn_trans {V : Type*} (G : SimpleGraph V) {ℓ : ℕ}
    {α β γ : V → Fin ℓ} {m₁ m₂ : ℕ}
    (h₁ : ReachableIn G α β m₁) (h₂ : ReachableIn G β γ m₂) :
    ReachableIn G α γ (m₁ + m₂) := by
  obtain ⟨f, hf0, hflast, hfprop, hfstep⟩ := h₁
  obtain ⟨g, hg0, hglast, hgprop, hgstep⟩ := h₂
  let h : Fin (m₁ + m₂ + 1) → V → Fin ℓ := fun i =>
    if hi : i.1 ≤ m₁ then f ⟨i.1, Nat.lt_succ_of_le hi⟩
    else g ⟨i.1 - m₁, by omega⟩
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · simp [h, hf0]
  · simp only [h, Fin.val_last]
    split_ifs with hle
    · have hm2 : m₂ = 0 := by omega
      subst hm2
      have hidx : (⟨m₁ + 0, Nat.lt_succ_of_le hle⟩ : Fin (m₁ + 1)) = Fin.last m₁ :=
        Fin.ext (by simp)
      rw [hidx, hflast, ← hg0, Subsingleton.elim (0 : Fin 1) (Fin.last 0), hglast]
    · convert hglast using 2
      ext
      simp
  · intro i
    simp only [h]
    split_ifs with hi
    · exact hfprop _
    · exact hgprop _
  · intro i u w hu hw
    by_cases hlt : i.1 < m₁
    · have h1 : i.castSucc.1 ≤ m₁ := by simp; omega
      have h2 : i.succ.1 ≤ m₁ := by simp; omega
      simp only [h, h1, h2, ↓reduceDIte] at hu hw
      exact hfstep ⟨i.1, hlt⟩ u w hu hw
    · have hge : m₁ ≤ i.1 := by omega
      by_cases heq : i.1 = m₁
      · have h1 : i.castSucc.1 ≤ m₁ := by simp [heq]
        have h2 : ¬ i.succ.1 ≤ m₁ := by simp [heq]
        simp only [h, h1, h2, ↓reduceDIte] at hu hw
        have hfeq : f ⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ = g 0 := by
          have : (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (m₁ + 1)) = Fin.last m₁ := by
            ext; simp [heq]
          rw [this, hflast, hg0]
        rw [hfeq] at hu hw
        have hidx : (⟨i.succ.1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
            (⟨0, by omega⟩ : Fin m₂).succ := by
          ext; simp [heq]
        rw [hidx] at hu hw
        exact hgstep ⟨0, by omega⟩ u w hu hw
      · have h1 : ¬ i.castSucc.1 ≤ m₁ := by simp; omega
        have h2 : ¬ i.succ.1 ≤ m₁ := by simp; omega
        simp only [h, h1, h2, ↓reduceDIte] at hu hw
        have hj : i.1 - m₁ < m₂ := by omega
        have hc1 : (⟨i.castSucc.1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
            (⟨i.1 - m₁, hj⟩ : Fin m₂).castSucc := by
          ext; simp
        have hc2 : (⟨i.succ.1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
            (⟨i.1 - m₁, hj⟩ : Fin m₂).succ := by
          ext; simp; omega
        rw [hc1, hc2] at hu hw
        exact hgstep ⟨i.1 - m₁, hj⟩ u w hu hw

private def induceSub {V : Type*} (G : SimpleGraph V) (p : V → Prop) :
    SimpleGraph {v : V // p v} where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩

private lemma isDegenerate_induce {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (hG : G.IsDegenerate d) (p : V → Prop) :
    (induceSub G p).IsDegenerate d := by
  classical
  intro s hs
  let s' : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hs' : s'.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨x.1, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  obtain ⟨v, hv', hdeg⟩ := hG s' hs'
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv'
  refine ⟨w, hw, ?_⟩
  have hle : ((induceSub G p).neighborsWithin s w).card ≤
      (G.neighborsWithin s' w.1).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro x hx
    rw [SimpleGraph.neighborsWithin, Finset.mem_coe, Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, hx.2⟩
  exact hle.trans hdeg

private lemma lift_one_step {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) (v : V) (hdeg : (G.neighborsWithin Finset.univ v).card ≤ d)
    (α' β' : {u : V // u ≠ v} → Fin (d + 2))
    (hβ' : IsProper (induceSub G (fun u => u ≠ v)) β')
    (hstep : ∀ x y : {u : V // u ≠ v}, α' x ≠ β' x → α' y ≠ β' y → x = y)
    (γ : V → Fin (d + 2)) (hγ : IsProper G γ)
    (hagree : ∀ x : {u : V // u ≠ v}, γ x.1 = α' x) :
    ∃ (γ' : V → Fin (d + 2)) (m : ℕ),
      IsProper G γ' ∧ (∀ x : {u : V // u ≠ v}, γ' x.1 = β' x) ∧ ReachableIn G γ γ' m := by
  classical
  by_cases heq : α' = β'
  · refine ⟨γ, 0, hγ, ?_, reachableIn_refl G γ hγ⟩
    intro x
    rw [hagree x, heq]
  · have hex : ∃ x₀ : {u : V // u ≠ v}, α' x₀ ≠ β' x₀ := by
      by_contra h
      push Not at h
      exact heq (funext h)
    obtain ⟨x₀, hx₀⟩ := hex
    have hother : ∀ x : {u : V // u ≠ v}, x ≠ x₀ → α' x = β' x := by
      intro x hx
      by_contra hne
      exact hx (hstep x x₀ hne hx₀)
    let cnew : Fin (d + 2) := β' x₀
    by_cases hconflict : G.Adj v x₀.1 ∧ γ v = cnew
    · let forbidden : Finset (Fin (d + 2)) :=
        insert cnew ((G.neighborsWithin Finset.univ v).image γ)
      have hcard_lt : forbidden.card < (Finset.univ : Finset (Fin (d + 2))).card := by
        have h1 : forbidden.card ≤ ((G.neighborsWithin Finset.univ v).image γ).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : ((G.neighborsWithin Finset.univ v).image γ).card ≤
            (G.neighborsWithin Finset.univ v).card := Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hex_free : (Finset.univ \ forbidden).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff]
        have hsub : forbidden ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.inter_eq_left.mpr hsub]
        omega
      obtain ⟨k', hk'⟩ := hex_free
      have hk'_not : k' ∉ forbidden := (Finset.mem_sdiff.mp hk').2
      have hk'_ne_cnew : k' ≠ cnew := fun h => hk'_not (Finset.mem_insert.mpr (Or.inl h))
      have hk'_not_nbr : ∀ w : V, G.Adj v w → γ w ≠ k' := by
        intro w hvw hEq
        apply hk'_not
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, ?_, hEq⟩)
        simp [SimpleGraph.neighborsWithin, hvw]
      let γ₁ : V → Fin (d + 2) := Function.update γ v k'
      have hγ₁ : IsProper G γ₁ := by
        intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := hab.ne'
          simp only [γ₁, Function.update_self, Function.update_of_ne hb]
          exact (hk'_not_nbr b hab).symm
        · by_cases hb : b = v
          · subst hb
            simp only [γ₁, Function.update_self, Function.update_of_ne ha]
            exact hk'_not_nbr a hab.symm
          · simp only [γ₁, Function.update_of_ne ha, Function.update_of_ne hb]
            exact hγ a b hab
      let γ₂ : V → Fin (d + 2) := Function.update γ₁ x₀.1 cnew
      have hγ₂_agree : ∀ x : {u : V // u ≠ v}, γ₂ x.1 = β' x := by
        intro x
        by_cases hx : x = x₀
        · subst hx
          simp [γ₂, cnew]
        · have hxne : x.1 ≠ x₀.1 := fun h => hx (Subtype.ext h)
          simp only [γ₂, Function.update_of_ne hxne, γ₁, Function.update_of_ne x.2]
          rw [hagree x, hother x hx]
      have hγ₂ : IsProper G γ₂ := by
        intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := hab.ne'
          have hγ₂a : γ₂ a = k' := by
            simp [γ₂, Function.update_of_ne x₀.2.symm, γ₁]
          rw [hγ₂a]
          by_cases hbx : b = x₀.1
          · subst hbx
            simp only [γ₂, Function.update_self]
            exact hk'_ne_cnew
          · simp only [γ₂, Function.update_of_ne hbx, γ₁, Function.update_of_ne hb]
            exact (hk'_not_nbr b hab).symm
        · by_cases hb : b = v
          · subst hb
            have hγ₂b : γ₂ b = k' := by
              simp [γ₂, Function.update_of_ne x₀.2.symm, γ₁]
            rw [hγ₂b]
            by_cases hax : a = x₀.1
            · subst hax
              simp only [γ₂, Function.update_self]
              exact hk'_ne_cnew.symm
            · simp only [γ₂, Function.update_of_ne hax, γ₁, Function.update_of_ne ha]
              exact hk'_not_nbr a hab.symm
          · rw [hγ₂_agree ⟨a, ha⟩, hγ₂_agree ⟨b, hb⟩]
            exact hβ' ⟨a, ha⟩ ⟨b, hb⟩ hab
      refine ⟨γ₂, 1 + 1, hγ₂, hγ₂_agree, ?_⟩
      exact reachableIn_trans G
        (reachableIn_single G γ v k' hγ hγ₁)
        (reachableIn_single G γ₁ x₀.1 cnew hγ₁ hγ₂)
    · let γ' : V → Fin (d + 2) := Function.update γ x₀.1 cnew
      have hγ'_agree : ∀ x : {u : V // u ≠ v}, γ' x.1 = β' x := by
        intro x
        by_cases hx : x = x₀
        · subst hx
          simp [γ', cnew]
        · have hxne : x.1 ≠ x₀.1 := fun h => hx (Subtype.ext h)
          simp only [γ', Function.update_of_ne hxne]
          rw [hagree x, hother x hx]
      have hγ' : IsProper G γ' := by
        intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := hab.ne'
          have hγ'a : γ' a = γ a := by simp [γ', Function.update_of_ne x₀.2.symm]
          rw [hγ'a]
          by_cases hbx : b = x₀.1
          · subst hbx
            simp only [γ', Function.update_self]
            intro hEq
            exact hconflict ⟨hab, hEq⟩
          · simp only [γ', Function.update_of_ne hbx]
            exact hγ a b hab
        · by_cases hb : b = v
          · subst hb
            have hγ'b : γ' b = γ b := by simp [γ', Function.update_of_ne x₀.2.symm]
            rw [hγ'b]
            by_cases hax : a = x₀.1
            · subst hax
              simp only [γ', Function.update_self]
              intro hEq
              exact hconflict ⟨hab.symm, hEq.symm⟩
            · simp only [γ', Function.update_of_ne hax]
              exact hγ a b hab
          · rw [hγ'_agree ⟨a, ha⟩, hγ'_agree ⟨b, hb⟩]
            exact hβ' ⟨a, ha⟩ ⟨b, hb⟩ hab
      exact ⟨γ', 1, hγ', hγ'_agree, reachableIn_single G γ x₀.1 cnew hγ hγ'⟩

private lemma connected_card {d : ℕ} :
    ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V],
      Fintype.card V = k →
      ∀ (G : SimpleGraph V), G.IsDegenerate d →
        ∀ α β : V → Fin (d + 2), IsProper G α → IsProper G β →
          ∃ m, ReachableIn G α β m := by
  intro k
  induction k with
  | zero =>
    intro V _ _ hcard G _ α β hα _
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hαβ : α = β := funext fun v => hempty.elim v
    subst hαβ
    exact ⟨0, reachableIn_refl G α hα⟩
  | succ k ih =>
    intro V _ _ hcard G hG α β hα hβ
    have hnonempty : (Finset.univ : Finset V).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ, hcard]
      omega
    obtain ⟨v, _, hdeg⟩ := hG Finset.univ hnonempty
    let V' := {u : V // u ≠ v}
    have hcard' : Fintype.card V' = k := by
      have h1 : Fintype.card V' = (Finset.univ.erase v).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext x
        simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
      omega
    let G' : SimpleGraph V' := induceSub G (fun u => u ≠ v)
    have hG' : G'.IsDegenerate d := isDegenerate_induce G hG (fun u => u ≠ v)
    let α' : V' → Fin (d + 2) := fun x => α x.1
    let β' : V' → Fin (d + 2) := fun x => β x.1
    have hα' : IsProper G' α' := fun x y hxy => hα x.1 y.1 hxy
    have hβ' : IsProper G' β' := fun x y hxy => hβ x.1 y.1 hxy
    obtain ⟨m', f, hf0, hflast, hfprop, hfstep⟩ := ih V' hcard' G' hG' α' β' hα' hβ'
    have hwalk : ∀ j : ℕ, (hj : j ≤ m') →
        ∃ (γ : V → Fin (d + 2)) (m : ℕ),
          IsProper G γ ∧ (∀ x : V', γ x.1 = f ⟨j, Nat.lt_succ_of_le hj⟩ x) ∧
          ReachableIn G α γ m := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨α, 0, hα, ?_, reachableIn_refl G α hα⟩
        intro x
        change α x.1 = f 0 x
        rw [hf0]
      | succ j ihj =>
        intro hj
        obtain ⟨γ, m₁, hγ, hagree, hreach₁⟩ := ihj (Nat.le_of_succ_le hj)
        have hstepj : ∀ x y : V',
            f ⟨j, by omega⟩ x ≠ f ⟨j + 1, Nat.lt_succ_of_le hj⟩ x →
            f ⟨j, by omega⟩ y ≠ f ⟨j + 1, Nat.lt_succ_of_le hj⟩ y → x = y := by
          intro x y hx hy
          exact hfstep ⟨j, by omega⟩ x y hx hy
        obtain ⟨γ', m₂, hγ', hagree', hreach₂⟩ :=
          lift_one_step G v hdeg (f ⟨j, by omega⟩) (f ⟨j + 1, Nat.lt_succ_of_le hj⟩)
            (hfprop _) hstepj γ hγ hagree
        exact ⟨γ', m₁ + m₂, hγ', hagree', reachableIn_trans G hreach₁ hreach₂⟩
    obtain ⟨γ, m, hγ, hagree, hreach⟩ := hwalk m' (le_refl m')
    have hupd_eq : Function.update γ v (β v) = β := by
      funext u
      by_cases hu : u = v
      · subst hu; simp
      · simp only [Function.update_of_ne hu]
        have := hagree ⟨u, hu⟩
        change γ u = f (Fin.last m') ⟨u, hu⟩ at this
        rw [hflast] at this
        exact this
    have hlast_step : ReachableIn G γ β 1 := by
      rw [← hupd_eq]
      exact reachableIn_single G γ v (β v) hγ (by rw [hupd_eq]; exact hβ)
    exact ⟨m + 1, reachableIn_trans G hreach hlast_step⟩

theorem connected_proof :
    ∀ (d n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ∃ m, ReachableIn G α β m :=
  fun _d n G hG α β hα hβ =>
    connected_card n (Fin n) (Fintype.card_fin n) G hG α β hα hβ

end CerecedaRecoloringConnected
