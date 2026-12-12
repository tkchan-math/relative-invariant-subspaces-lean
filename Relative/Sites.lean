import Relative.Structure
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! ## Simultaneous realization of site flips in Proposition 4.1

Here A is the algebraic union of the prefix matrix algebras. Work with
the endpoints already selected in Lemma 4.3. No convergence of infinite
products of elements of the algebra is needed. -/
namespace Relative
open Filter
noncomputable section
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The local unitary W H, including preservation of the state. The
projections and the endpoint flip are in the centralizer. -/
theorem site_change (φ : A →ₗ[ℂ] ℂ) (a b X Z : A) (H : unitary A)
    (ha : a*a = a) (hb : b*b = b) (hab : a*b = 0) (hba : b*a = 0)
    (ht : a+b = 1) (hx : X*X = 1) (hxa : X*a = a*X) (hxb : X*b = b*X)
    (hza : Z*a = a*Z) (hzb : Z*b = b*Z) (anti : X*Z = -(Z*X))
    (sa : star a = a) (sb : star b = b) (sx : star X = X)
    (ca : ∀ y, φ (a*y) = φ (y*a)) (cb : ∀ y, φ (b*y) = φ (y*b))
    (cx : ∀ y, φ (X*y) = φ (y*X)) (ch : ∀ y, φ (H.val*y) = φ (y*H.val))
    (had : H.val*X*star H.val = Z) :
    ∃ V : unitary A, V.val = (a + b*X)*H.val ∧
      Unitary.conjStarAlgAut ℂ A V X = (a-b)*Z ∧
      ∀ y, φ (Unitary.conjStarAlgAut ℂ A V y) = φ y := by
  let W := a + b*X
  obtain ⟨sq,flip⟩ := controlled_flip a b X Z ha hb hab hba ht hx hxa hxb hza hzb anti
  have sw : star W = W := by simp only [W, star_add, star_mul, sa, sb, sx, hxb]
  have cw (y : A) : φ (W*y) = φ (y*W) := by
    dsimp only [W]
    rw [add_mul,mul_add y,map_add,map_add,ca,mul_assoc b,cb,mul_assoc X,cx,mul_assoc y]
  let V : unitary A := (⟨W, by rw [Unitary.mem_iff, sw]; exact ⟨sq,sq⟩⟩ : unitary A) * H
  have cv (y : A) : φ (V.val*y) = φ (y*V.val) := by
    change φ (W*H.val*y) = φ (y*(W*H.val))
    rw [mul_assoc,cw,mul_assoc H.val,ch,mul_assoc]
  refine ⟨V,rfl,?_,?_⟩
  · change W*H.val*X*star (W*H.val) = _
    rw [star_mul,sw,mul_assoc W,← mul_assoc _ (star H.val),mul_assoc W,had]
    exact flip
  · intro y
    change φ (V.val*y*star V.val) = φ y
    rw [mul_assoc,cv,mul_assoc,V.property.1,mul_one]

def stages (f : ℕ → A ≃⋆ₐ[ℂ] A) : ℕ → A ≃⋆ₐ[ℂ] A
  | 0 => StarAlgEquiv.refl ℂ A
  | n+1 => (stages f n).trans (f n)

/-- Build one state-preserving automorphism, including surjectivity.
D n is the prefix through the first n disjoint blocks. -/
theorem simultaneous_sites (φ : A →ₗ[ℂ] ℂ) (D : ℕ → Set A) (X u : ℕ → A)
    (f : ℕ → A ≃⋆ₐ[ℂ] A) (cover : ∀ x, ∃ n, x ∈ D n)
    (earlier : ∀ n k, k < n → Set.MapsTo (f k) (D n) (D n))
    (later : ∀ n k, n ≤ k → ∀ x ∈ D n, f k x = x)
    (past : ∀ n k, k < n → f k (X n) = X n)
    (localize : ∀ n, u n ∈ D (n+1)) (send : ∀ n, f n (X n) = u n)
    (preserve : ∀ n y, φ (f n y) = φ y) :
    ∃ α : A ≃⋆ₐ[ℂ] A, (∀ y, φ (α y) = φ y) ∧ (∀ n, α (X n) = u n) ∧
      ∀ y, ∀ᶠ n in atTop, stages f n y = α y := by
  have stay (n k : ℕ) (hk : k ≤ n) (x : A) (hx : x ∈ D n) : stages f k x ∈ D n := by
    induction k with
    | zero => exact hx
    | succ k ih => exact earlier n k hk (ih (by omega))
  have stop (n : ℕ) (x : A) (hx : stages f n x ∈ D n) :
      ∀ᶠ k in atTop, stages f k x = stages f n x := by
    filter_upwards [eventually_ge_atTop n] with k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [stages,StarAlgEquiv.trans_apply,ih,later n k hk _ hx]
  have stabilized (x : A) : ∃ y, ∀ᶠ k in atTop, stages f k x = y := by
    obtain ⟨n,hn⟩ := cover x
    exact ⟨_,stop n x (stay n n le_rfl x hn)⟩
  choose g hg using stabilized
  have unique (x y : A) (h : ∀ᶠ k in atTop, stages f k x = y) : g x = y := by
    obtain ⟨_,a,b⟩ := ((hg x).and h).exists
    exact a.symm.trans b
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      obtain ⟨k,hx,hy⟩ := ((hg x).and (hg y)).exists
      exact (stages f k).injective (hx.trans (e.trans hy.symm))
    · intro y
      obtain ⟨n,hn⟩ := cover y
      let x := (stages f n).symm y
      have h : stages f n x = y := (stages f n).apply_symm_apply y
      exact ⟨x,(unique x _ (stop n x (h.symm ▸ hn))).trans h⟩
  let α : A ≃⋆ₐ[ℂ] A :=
    { Equiv.ofBijective g bij with
      map_add' := fun x y => unique (x+y) (g x + g y) (by
        filter_upwards [hg x,hg y] with k hx hy
        rw [map_add,hx,hy])
      map_mul' := fun x y => unique (x*y) (g x * g y) (by
        filter_upwards [hg x,hg y] with k hx hy
        rw [map_mul,hx,hy])
      map_smul' := fun c x => unique (c • x) (c • g x) (by
        filter_upwards [hg x] with k hx
        rw [map_smul,hx])
      map_star' := fun x => unique (star x) (star (g x)) (by
        filter_upwards [hg x] with k hx
        rw [map_star,hx]) }
  refine ⟨α,?_,?_,hg⟩
  · intro y
    obtain ⟨k,hk⟩ := (hg y).exists
    change φ (g y) = φ y
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [stages,StarAlgEquiv.trans_apply,preserve,ih]
  · intro n
    have h (k : ℕ) (hk : k ≤ n) : stages f k (X n) = X n := by
      induction k with
      | zero => rfl
      | succ k ih => rw [stages,StarAlgEquiv.trans_apply,ih (by omega),past n k hk]
    have h' : stages f (n+1) (X n) = u n := by
      rw [stages,StarAlgEquiv.trans_apply,h n le_rfl,send]
    exact (unique _ _ (stop (n+1) (X n) (h'.symm ▸ localize n))).trans h'

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- A state-preserving algebraic automorphism is spatial on the GNS
space. The isometry is onto, even if the map into cyclic vectors is
given without an injectivity assumption. -/
theorem spatial_extension (φ : A →ₗ[ℂ] ℂ) (α : A ≃⋆ₐ[ℂ] A)
    (preserve : ∀ y, φ (α y) = φ y)
    (ev : A →ₗ[ℂ] G) (hd : DenseRange ev)
    (nsq : ∀ y, ‖ev y‖^2 = (φ (star y * y)).re)
    (π : A → G →L[ℂ] G) (rep : ∀ x y, π x (ev y) = ev (x*y)) :
    ∃ U : G ≃ₗᵢ[ℂ] G, (∀ y, U (ev y) = ev (α y)) ∧
      ∀ x, U.conjStarAlgEquiv (π x) = π (α x) := by
  let L : A ≃ₗ[ℂ] A :=
    { Equiv.ofBijective α α.bijective with
      map_add' := map_add α
      map_smul' := map_smul α }
  have iso (y : A) : ‖ev (L y)‖ = ‖ev y‖ := by
    change ‖ev (α y)‖ = _
    have sq : ‖ev (α y)‖^2 = ‖ev y‖^2 := by
      rw [nsq,nsq,← map_star,← map_mul,preserve]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq
  let U := L.extendOfIsometry ev ev hd hd iso
  have core (y : A) : U (ev y) = ev (α y) := L.extendOfIsometry_eq ev ev hd hd iso y
  refine ⟨U,core,fun x => ?_⟩
  have h (w : G) : U (π x w) = π (α x) (U w) := by
    refine hd.induction_on (p := fun z => U (π x z) = π (α x) (U z)) w
      (isClosed_eq (U.continuous.comp (π x).continuous) ((π (α x)).continuous.comp U.continuous)) ?_
    intro y
    rw [rep,core,core,rep,map_mul]
  ext w
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,h,U.apply_symm_apply]

/-- The double commutant of all prefix matrices is carried onto itself.
The pointwise commutant formulation avoids any countability assumption
on an approximating net of operators. -/
theorem normalizes_generated (π : A → G →L[ℂ] G) (α : A ≃⋆ₐ[ℂ] A)
    (U : G ≃ₗᵢ[ℂ] G) (h : ∀ x, U.conjStarAlgEquiv (π x) = π (α x))
    (M : VonNeumannAlgebra G)
    (gen : ∀ x, x ∈ M ↔ ∀ b : G →L[ℂ] G, (∀ a, b * π a = π a * b) → x*b = b*x) :
    ∀ x, U.conjStarAlgEquiv x ∈ M ↔ x ∈ M := by
  let F := U.conjStarAlgEquiv
  have same (b : G →L[ℂ] G) :
      (∀ a, F b * π a = π a * F b) ↔ ∀ a, b * π a = π a * b := by
    constructor
    · intro c a
      apply F.injective
      change F (b * π a) = F (π a * b)
      rw [map_mul F,map_mul F,show F (π a) = π (α a) from h a,c]
    · intro c a
      obtain ⟨a,rfl⟩ := α.surjective a
      change F b * π (α a) = π (α a) * F b
      rw [← show F (π a) = π (α a) from h a,← map_mul,← map_mul,c]
  intro x
  rw [gen,gen]
  constructor
  · intro hc b hb
    apply F.injective
    rw [map_mul,map_mul]
    exact hc _ ((same b).mpr hb)
  · intro hc b hb
    obtain ⟨b,rfl⟩ := F.surjective b
    exact (map_mul F x b).symm.trans
      ((congrArg F (hc b ((same b).mp hb))).trans (map_mul F b x))

/-- Zero-based sequences. The first component occupies the manuscript's
odd sites and the second its independent even sites. -/
def interlace : ((ℕ → Bool) × (ℕ → Bool)) ≃ (ℕ → Bool) where
  toFun p i := if i % 2 = 0 then p.1 (i/2) else p.2 (i/2)
  invFun x := (fun i => x (2*i), fun i => x (2*i+1))
  left_inv p := by
    apply Prod.ext <;> funext i
    · simp only [show (2*i)%2=0 by omega, show 2*i/2=i by omega,ite_true]
    · simp only [ite_eq_right (show (2*i+1)%2≠0 by omega),show (2*i+1)/2=i by omega]
  right_inv x := by
    funext i
    dsimp
    split
    · exact congrArg x (show 2*(i/2)=i by omega)
    · exact congrArg x (show 2*(i/2)+1=i by omega)

theorem interlace_tail (p q : (ℕ → Bool) × (ℕ → Bool)) :
    (interlace p =ᶠ[atTop] interlace q) ↔ (p.1 =ᶠ[atTop] q.1) ∧ (p.2 =ᶠ[atTop] q.2) := by
  simp only [EventuallyEq, eventually_atTop]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨⟨n, fun i hi => ?_⟩,⟨n, fun i hi => ?_⟩⟩
    · simpa only [interlace,Equiv.coe_fn_mk,show (2*i)%2=0 by omega, show 2*i/2=i by omega,ite_true] using h (2*i) (by omega)
    · simpa only [interlace,Equiv.coe_fn_mk,ite_eq_right (show (2*i+1)%2≠0 by omega),show (2*i+1)/2=i by omega]
        using h (2*i+1) (by omega)
  · rintro ⟨⟨n,hn⟩,⟨m,hm⟩⟩
    refine ⟨2*(n+m),fun i hi => ?_⟩
    simp only [interlace,Equiv.coe_fn_mk,hn (i/2) (by omega),hm (i/2) (by omega)]

end
end Relative
