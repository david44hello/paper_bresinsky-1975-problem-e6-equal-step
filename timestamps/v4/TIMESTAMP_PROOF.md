# Cryptographic Timestamp Proof — paper_bresinsky-1975-problem-e6-equal-step (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bresinsky-1975-problem-e6-equal-step (v4)`
- **Proof Package Generated:** `2026-12-23 04:25:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `30871f877e0b55e3903a6e0756b0489fc782c80a8ef6f911f5e48c65abe498a5`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:25:15 UTC** (signed by DigiCert, serial `0xD83DD3A1DB3FD1AAC6110F7C94F04990`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4_frozen.pdf` | 690,168 | `216ce103d7bf147796012c2873e3fd2abfbe3d59a9f5ca4cf219ceec1249ab4e` |
| `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4.tex` | 158,503 | `dbfa1feefe2b3562de137c7a50d3727465763e7bc6736691f5555347326d3380` |
| `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4_source.zip` | 54,015 | `1771a3f67a1f57e8279efc865897295b9106c46099969c0e0fadf988f6b29156` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `30871f877e0b55e3903a6e0756b0489fc782c80a8ef6f911f5e48c65abe498a5`) at **`2026-12-23 04:25:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4_frozen.pdf.tsr` certifies `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4_frozen.pdf` (SHA-256 `216ce103d7bf147796012c2873e3fd2abfbe3d59a9f5ca4cf219ceec1249ab4e`) at **`2026-12-23 04:25:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `30871f877e0b55e3903a6e0756b0489fc782c80a8ef6f911f5e48c65abe498a5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4_frozen.pdf.ots` certifies `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4_frozen.pdf` (SHA-256 `216ce103d7bf147796012c2873e3fd2abfbe3d59a9f5ca4cf219ceec1249ab4e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551603
- **GitHub:** https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551603`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4_frozen.pdf` and `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
