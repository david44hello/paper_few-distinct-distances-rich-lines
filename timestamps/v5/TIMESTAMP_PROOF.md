# Cryptographic Timestamp Proof — paper_few-distinct-distances-rich-lines (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_few-distinct-distances-rich-lines (v5)`
- **Proof Package Generated:** `2026-12-23 11:48:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `88f8fc76b2925325cb3620e91b31eb3d18a9f3887888b53df2ee4ad675d47d56`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:48:27 UTC** (signed by DigiCert, serial `0xA22FD0CEF1C464F83A390405BC26B31F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:48 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `few_distinct_distances_rich_lines_v5_frozen.pdf` | 689,447 | `cf4e58b3436f997c751f7311364272758341f147bab91f85e0e5b5158fc13d0e` |
| `few_distinct_distances_rich_lines_v5.tex` | 144,081 | `e1b5e03ea1fb94301a46aa77f4c0e26bbd3a315399d6ee197874de017df389e0` |
| `few_distinct_distances_rich_lines_v5_source.zip` | 49,376 | `0c0f173fc039fa8a5ef361cd6039b4d69197c7d9f4a2615bc053581f4bd33932` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `88f8fc76b2925325cb3620e91b31eb3d18a9f3887888b53df2ee4ad675d47d56`) at **`2026-12-23 11:48:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `few_distinct_distances_rich_lines_v5_frozen.pdf.tsr` certifies `few_distinct_distances_rich_lines_v5_frozen.pdf` (SHA-256 `cf4e58b3436f997c751f7311364272758341f147bab91f85e0e5b5158fc13d0e`) at **`2026-12-23 11:48:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `88f8fc76b2925325cb3620e91b31eb3d18a9f3887888b53df2ee4ad675d47d56`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:48 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `few_distinct_distances_rich_lines_v5_frozen.pdf.ots` certifies `few_distinct_distances_rich_lines_v5_frozen.pdf` (SHA-256 `cf4e58b3436f997c751f7311364272758341f147bab91f85e0e5b5158fc13d0e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:48 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25564138
- **GitHub:** https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25564138`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v5`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_few-distinct-distances-rich-lines`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `few_distinct_distances_rich_lines_v5_frozen.pdf` and `few_distinct_distances_rich_lines_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
