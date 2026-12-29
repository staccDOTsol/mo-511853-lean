# Changelog

## 2026-12-29T14:17:00Z

- Initial release of `mo-511853-lean`.
- Added `MO511853.lean` (`617` lines, `30,067` bytes, SHA256 `787c30d8aedc70f4ad9616083f44af965a505ab3862dfa977d3e4d3e2988e69b`): standalone zero-import Lean `4.37.1` proof of the algebraic two-circle cap, concentric-circles obstruction, and complete negative resolution for `n = 3, 4, 5` of MathOverflow 511853 (`formal-conjectures#12832`) over any formally real field.
- Added MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1` (`-DautoImplicit=false`) passes with `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` imports, and all exported theorems strictly within `[propext, Classical.choice, Quot.sound]`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
