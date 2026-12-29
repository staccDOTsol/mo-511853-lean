> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# mo-511853-lean

Standalone zero-import Lean `4.37.1` proof of the exact algebraic two-circle cap and complete negative resolution for `n = 3, 4, 5` of [MathOverflow 511853](https://mathoverflow.net/questions/511853) ([google-deepmind/formal-conjectures#12832](https://github.com/google-deepmind/formal-conjectures/pull/12832)): can points of `S_n` (vertices and diagonal intersections of a regular `n`-gon) form a regular `n`-gon with a different center?

## Proved theorems (over ANY formally real field `RealField K`)

1. **`line_circle_at_most_two`:** No three distinct points in `K x K` lie simultaneously on a nondegenerate line `a * x + b * y = d` (`(a, b) != (0, 0)`) and a centered circle `x^2 + y^2 = r^2`.
2. **`two_circles_at_most_two`:** No three distinct points in `K x K` lie simultaneously on a centered circle `norm2 p = r^2` and an off-center circle `dist2 p c = w^2` (`c != (0, 0)`).
3. **`concentric_circles_offcenter_cap` & `concentric_circles_with_origin_cap`:** Any duplicate-free list of points on an off-center circle inside `m` concentric centered circles has length at most `2 * m` (and at most `2 * m + 1` if the origin is also allowed).
4. **`mo511853_no_offcenter_n3`, `mo511853_no_offcenter_n4`, `mo511853_no_offcenter_n5`:** Complete negative resolution for `n = 3, 4, 5`: no off-center circle contains `n` distinct points of `S_n` (for any inner radius `r5` when `n = 5`), ruling out all off-center concyclic `n`-tuples and in particular all off-center regular `n`-gons.

## Honest scope

- **Proved:** Exact algebraic two-circle cap over any formally real field (zero floating-point, zero approximations), concentric-circles obstruction theorem for all `n`, and complete negative resolution for `n = 3, 4, 5`.
- **Open:** Cases `n >= 6` (where `2 * R_pos(n) + 1 >= n`) remain open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO511853.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms` on all exported theorems: strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
